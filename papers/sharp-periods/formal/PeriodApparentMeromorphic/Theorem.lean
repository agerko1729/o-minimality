module

public import PeriodApparentMeromorphic.Germs

@[expose] public section

/-!
# Lattices from meromorphic horizontal frames on transverse curves
-/

namespace SharpPeriods.ApparentMeromorphic

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Horizontal frames on punctured arcs
-/

section mTrack

open ApparentLattice
open scoped Classical Topology Matrix
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} (F : FormalConnection.Flat B (Fin r → B)) (x : A →ₐ[ℂ] ℂ) (D : Derivation ℂ A A)

def pair (y : ℂ → B →ₐ[ℂ] ℂ) (G : ℂ → Matrix (Fin r) (Fin r) ℂ) (w : Fin r → B) (i : Fin r) (z : ℂ) :=
  ((y z ∘ w) ᵥ* G z) i

structure Track extends Arc x D where
  y : ℂ → B →ₐ[ℂ] ℂ
  projects : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ a, y z (algebraMap A B a) = point z a
  G : ℂ → Matrix (Fin r) (Fin r) ℂ
  mer : Mer G
  unit : ∀ᶠ z in 𝓝[≠] (0 : ℂ), IsUnit (G z).det
  horizontal : ∀ w i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), HasDerivAt (pair y G w i) (pair y G ((scalars A F).apply D w) i z) z

namespace Track
variable {F x D} (c : Track F x D) (p : A)

def read := pair c.y c.G

theorem basis (i b : Fin r) (z : ℂ) : c.read (Pi.basisFun B (Fin r) i) b z = c.G z i b := by
  have he : c.y z ∘ Pi.basisFun B (Fin r) i = Pi.single i 1 := by
    funext j
    simp [Pi.basisFun_apply,Pi.single_apply,apply_ite]
  rw [read,pair,he,Matrix.single_vecMul,one_smul]
  rfl

theorem smul (w : Fin r → B) (i : Fin r) (k : ℕ) :
    c.read (p^k • w) i =ᶠ[𝓝[≠] (0 : ℂ)] fun z => c.point z p^k * c.read w i z := by
  filter_upwards [c.projects] with z hz
  have he : c.y z ∘ (p^k • w) = c.point z p^k • (c.y z ∘ w) := by
    funext j
    change c.y z (p^k • w j) = c.point z p^k * c.y z (w j)
    rw [Algebra.smul_def,map_mul,hz,map_pow]
  unfold read pair
  rw [he,Matrix.smul_vecMul]
  rfl

theorem iterate (w : Fin r → B) (i : Fin r) (h : Ext (c.read w i)) (j : ℕ) :
    Ext (c.read (((scalars A F).apply D)^[j] w) i) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply']
    refine ih.deriv.congr ?_
    exact (c.horizontal _ i).mono fun _ hz => hz.deriv

theorem jets (hp : x p = 0) (b : B) (hb : Ext (fun z => c.y z b)) : Jets p D x b := by
  obtain ⟨g,hg,he⟩ := hb
  intro l a ha
  apply c.toArc.jets p a hp
  refine ⟨g,hg,?_⟩
  filter_upwards [c.projects,he] with z hz he
  rw [he,← hz a,← ha,map_mul,hz,map_pow]
end Track

end mTrack

/-!
## Inverting the frame after taking arbitrarily many derivatives
-/

section mRecover

open ApparentLattice
open scoped Classical Topology Matrix
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} (F : FormalConnection.Flat B (Fin r → B)) (x : A →ₐ[ℂ] ℂ) (D : Derivation ℂ A A)

namespace Track
variable {F x D} (c : Track F x D) (p : A) (k : ℕ)

theorem recover (hi : Good (fun z => (c.G z)⁻¹) (fun z => c.point z p) k)
    (w : Fin r → B) (hw : ∀ i, Ext (c.read w i)) (b : Fin r) : Ext (fun z => c.y z (p^k • w b)) := by
  apply (Ext.sum (fun i => (hw i).mul (Ext.of (hi i b)))).congr
  filter_upwards [c.projects,c.unit] with z hz hu
  have he : (∑ i, c.read w i z * (c.G z)⁻¹ i b) = c.y z (w b) := by
    change (((c.y z ∘ w) ᵥ* c.G z) ᵥ* (c.G z)⁻¹) b = _
    rw [Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ hu,Matrix.vecMul_one]
    rfl
  change (∑ i, c.read w i z * (c.point z p^k * (c.G z)⁻¹ i b)) = c.y z (p^k • w b)
  rw [Algebra.smul_def,map_mul,hz,map_pow,← he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

include c in
theorem bound (hp : x p = 0) : ∀ᶠ k : ℕ in atTop, ∀ (j : ℕ) (i b : Fin r),
    Jets p D x ((p^k • ((scalars A F).apply D)^[j] (p^k • Pi.basisFun B (Fin r) i)) b) := by
  filter_upwards [Mer.poles (c.analytic p) (by rw [c.center,hp]) c.mer] with k hk j i b
  apply c.jets p hp
  apply c.recover p k hk.2
  intro a
  apply c.iterate
  apply Ext.congr _ (c.smul p _ _ _).symm
  simp only [c.basis]
  exact Ext.of (hk.1 i a)
end Track

end mRecover

/-!
## Lattices from meromorphic horizontal frames on transverse curves
-/

section mTheorem

open ApparentLattice
open scoped Classical Topology Matrix
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
  {r : ℕ} (F : FormalConnection.Flat B (Fin r → B)) (x : A →ₐ[ℂ] ℂ) (D : Derivation ℂ A A)

open ApparentDivisor
variable {n : ℕ} {t : Fin n → A} (d : Fin n → Derivation ℂ A A) (q : A)

def Curves :=
  ∀ (p : A) (m : ℕ), q ∣ p^m → ∀ (v : Fin n → ℂ) (x : A →ₐ[ℂ] ℂ), x p = 0 → x (direction d v p) ≠ 0 →
    Nonempty (Track F x (direction d v))

theorem Curves.apparent (h : Curves F d q) : Apparent d F q :=
  fun p m hm v x hx hd => (h p m hm v x hx hd).some.bound p hx

theorem Curves.extension [Algebra.Smooth ℂ A] [IsLocalization.Away q B]
    (h : Curves F d q) (hc : Variation.Coordinates t d) (hq : IsRegular q) : Nonempty (Extension F q) :=
  (ApparentLattice.extend d F q hc hq (h.apparent F d q)).get

def Claims : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B]
    (q : A) [IsLocalization.Away q B], IsRegular q → ∀ (n r : ℕ)
    (t : Fin n → A) (d : Fin n → Derivation ℂ A A), Variation.Coordinates t d →
    ∀ F : FormalConnection.Flat B (Fin r → B), Curves F d q → Nonempty (Extension F q)

theorem verified : Claims := by
  intro A B _ _ _ _ _ _ _ _ q _ hq n r t d hc F h
  exact h.extension F d q hc hq

end mTheorem

end
end SharpPeriods.ApparentMeromorphic
