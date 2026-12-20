module

public import PeriodRelativeBettiMonodromy.Theorem

@[expose] public section

/-!
# Endpoint characterization and monodromy bounds without a global stability assumption
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Function CategoryTheory AlgebraicGeometry GeometricPeriods Monodromy Module
open scoped Schemes

/-- The two endpoint inclusions of the fiber into the pair pulled back along a loop. -/
structure Diagram where
  fiber : TopPair.{0}
  total : TopPair.{0}
  start : fiber ⟶ total
  finish : fiber ⟶ total

def diagram {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (F : Family A B) {s : A}
    (γ : Path s s) : Diagram :=
  ⟨F.pair s,F.bundle.pull γ,entry F γ 0 γ.source,entry F γ 1 γ.target⟩

def qFunctor (k : ℕ) := cochainFunctor ℚ ⋙ HomologicalComplex.homologyFunctor _ _ k

namespace Diagram

variable (D : Diagram) (k : ℕ)

abbrev C := H D.fiber k
abbrev Z := HZ D.fiber k
abbrev Q := cohom ℚ D.fiber k
def r := finrank ℂ (D.C k)
def e := exponent (D.r k)
def t := Nat.card (Universal.tor (D.Z k))

def Same {K : Type} [CommRing K] (A : TopPair.{0} ⥤ ModuleCat.{0} K) (x y : A.obj D.fiber) :=
  A.map D.start x = A.map D.finish y

def Restricts (x y : D.Q k) := ∃ b : cohom ℚ D.total k,
  (qFunctor k).map D.start.op b = x ∧ (qFunctor k).map D.finish.op b = y

structure Action where
  complex : D.C k ≃ₗ[ℂ] D.C k
  integral : D.Z k ≃ₗ[ℤ] D.Z k
  rational : D.Q k ≃ₗ[ℚ] D.Q k
  travels : ∀ x y, complex x = y ↔ D.Same (Cycles.Transport.singular k) x y
  moves : ∀ x y, integral x = y ↔ D.Same (RelativeBetti.integral k) x y
  restricts : ∀ x y, rational x = y ↔ D.Restricts k x y
  comparison : ∀ x, inc D.fiber k (integral x) = complex (inc D.fiber k x)
  duality : ∀ x y, Scalar.includeQ D.fiber k (rational x) (complex y) = Scalar.includeQ D.fiber k x y

instance : Subsingleton (D.Action k) := ⟨by
  intro a b
  have hc : a.complex = b.complex := LinearEquiv.ext fun x => (a.travels _ _).mpr ((b.travels _ _).mp rfl)
  have hz : a.integral = b.integral := LinearEquiv.ext fun x => (a.moves _ _).mpr ((b.moves _ _).mp rfl)
  have hq : a.rational = b.rational := LinearEquiv.ext fun x => (a.restricts _ _).mpr ((b.restricts _ _).mp rfl)
  cases a
  cases b
  cases hc
  cases hz
  cases hq
  rfl⟩

def Works (a : D.Action k) : Prop :=
  Killed a.complex (D.e k) (D.r k) ∧ Killed a.rational (D.e k) (D.r k) ∧
  (∀ x, ((a.integral.toLinearMap ^ D.e k - 1) ^ D.r k) x ∈ Universal.tor (D.Z k)) ∧
  (a.integral.toLinearMap ^ ((D.t k).factorial * D.e k) - 1) ^ (D.r k + 1) = 0

def Good := ∃! a, D.Works k a

theorem good [Module.Finite ℤ (D.Z k)] (a : D.Action k)
    (h : Killed a.complex (D.e k) (D.r k)) : D.Good k := by
  have hr (v : D.Q k) : Scalar.includeQ D.fiber k (a.rational v) =
      a.complex.symm.dualMap (Scalar.includeQ D.fiber k v) := by
    apply LinearMap.ext
    intro b
    obtain ⟨u,rfl⟩ := a.complex.surjective b
    change _ = Scalar.includeQ _ _ v (a.complex.symm (a.complex u))
    rw [LinearEquiv.symm_apply_apply,a.duality]
  have hq := sub a.rational a.complex.symm.dualMap (Scalar.includeQ D.fiber k).toAddMonoidHom hr
    ((Scalar.injective _ _).comp (Scalar.identify ℚ _ _).injective) (Monodromy.dual _ (Monodromy.inverse _ h))
  have ht (m : ℕ) (x : D.Z k) :
      ((a.integral.toLinearMap ^ (m * D.e k) - 1) ^ D.r k) x ∈ Universal.tor (D.Z k) := by
    apply (Universal.kernel (universal D.fiber k) _).mp
    rw [integer_powers _ _ _ a.comparison,pow_mul,repeated _ h,LinearMap.zero_apply]
  refine ⟨a,⟨h,hq,by simpa only [one_mul] using ht 1,?_⟩,fun b _ => Subsingleton.elim b a⟩
  rw [pow_succ']
  exact LinearMap.ext fun v => sub_eq_zero.mpr (fixes_torsion a.integral _ (ht _ v) (D.e k))

end Diagram

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) {s : Schemes.Point S} (γ : Path s s)

def action : (diagram P.space γ).Action P.degree where
  complex := Monodromy.cycles P γ
  integral := moveZ P.degree P.space P.stable γ
  rational := cohomMove P γ
  moves := integer_iff P.degree P.space P.stable γ
  restricts := cohom_iff P γ
  travels x y := by
    change _ ↔ ((Cycles.Transport.singular P.degree).map (entry P.space γ 0 γ.source)).hom x =
      ((Cycles.Transport.singular P.degree).map (entry P.space γ 1 γ.target)).hom y
    rw [← entering,← entering,← RationalHodge.enters P.space P.degree P.stable γ 1 γ.target x]
    exact (Local.faithful P.space P.degree γ P.stable 1 γ.target).eq_iff.symm
  comparison := integer_value P.degree P.space P.stable γ
  duality x y := by
    have h := (travelsQ P.space P.degree P.stable γ 1 γ.target _ _).mpr ((cohom_iff P γ x _).mp rfl)
    exact (congrArg (fun a => a (Monodromy.cycles P γ y)) h.symm).trans (RationalHodge.evaluate P.space P.degree P.stable γ 1 γ.target _ _)

theorem actual (h : Bound P γ) : (diagram P.space γ).Good P.degree :=
  ⟨action P γ,⟨h,h.singularQ,h.conclusion.free,h.integral⟩,fun a _ => Subsingleton.elim a _⟩

end SharpPeriods.RelativeBetti.DiscMonodromy
