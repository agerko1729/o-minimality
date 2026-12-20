module

public import PeriodAlgebraicBundleStokes.Tensor
public import PeriodHartshorne.Realization

@[expose] public section

/-! # Ambient representatives of Kähler forms on a smooth reading of a locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open Hartshorne AlgebraicBundleLine SharpLN.LN Cycles.Chains
open scoped Topology
variable {m n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] {S : Set (RealSpace m)}
    {V : R → RealSpace m → ℂ} (T : Hartshorne.Reads ℂ R S V)
namespace Integral
abbrev Field (n m : ℕ) := RealSpace m → Cycles.Form n m ℂ

structure Represents (ω : DeRham.Omega ℂ R n) (F : Field n m) : Prop where
  smooth : ∀ x ∈ S, ContDiffAt ℝ 1 F x
  value : ∀ t : Intrinsic.Test S n, Cycles.density t.map F t.point = (T.sample t (Cycles.frame n)).read ω
  d : ∀ t : Intrinsic.Test S (n+1), Cycles.density t.map (extDeriv F) t.point =
    (T.sample t (Cycles.frame (n+1))).read (DeRham.d ℂ R n ω)

theorem exists_field (ω : DeRham.Omega ℂ R n) : ∃ F, Represents T ω F := by
  obtain ⟨u,rfl⟩ := DeRham.symbol_surj ℂ ω
  obtain ⟨W,rfl⟩ : ∃ W : R → RealSpace (0+m) → ℂ, V = Hartshorne.slice W 0 := by
    refine ⟨fun a x => V a (fun i => x (i.natAdd 0)),?_⟩
    funext a x
    unfold Hartshorne.slice
    simp only [Fin.append_right]
  let A := atlas u W
  let h := Hartshorne.regular u T
  have g := h.realizes
  let j : Fin A.count := ⟨0,Nat.zero_lt_one⟩
  refine ⟨_,g.smooth,fun t => ?_,fun t => ?_⟩
  · have eq := g.value t (i := j) (mem_univ _)
    exact (DFunLike.congr_fun eq (Cycles.frame n)).trans (Hartshorne.read_value u T t _)
  have eq := g.derivative h t (i := j) (mem_univ _)
  exact (DFunLike.congr_fun eq (Cycles.frame (n+1))).trans (Hartshorne.read_derivative u T t _)

def field (ω : DeRham.Omega ℂ R n) : Field n m := (exists_field T ω).choose
theorem good (ω : DeRham.Omega ℂ R n) : Represents T ω (field T ω) := (exists_field T ω).choose_spec

theorem exterior (ω : DeRham.Omega ℂ R n) :
    Stokes.Agrees S (field T (DeRham.d ℂ R n ω)) (extDeriv (field T ω)) := by
  intro g x hg hx
  let t : Intrinsic.Test S (n+1) := ⟨g,x,hg,hx⟩
  exact ((good T _).value t).trans ((good T _).d t).symm

theorem add (ω η : DeRham.Omega ℂ R n) :
    Stokes.Agrees S (field T (ω+η)) (field T ω + field T η) := by
  intro g x hg hx
  let t : Intrinsic.Test S n := ⟨g,x,hg,hx⟩
  change Cycles.density t.map _ t.point = Cycles.density t.map (field T ω) t.point + Cycles.density t.map (field T η) t.point
  simp only [(good T _).value,map_add]

def LinearValues := ∀ x ∈ S, ∀ c, V (algebraMap ℂ R c) x = c

theorem smul (h : LinearValues (S := S) (V := V)) (b : ℂ) (ω : DeRham.Omega ℂ R n) :
    Stokes.Agrees S (field T (algebraMap ℂ R b • ω)) (b • field T ω) := by
  intro g x hg hx
  let t : Intrinsic.Test S n := ⟨g,x,hg,hx⟩
  change Cycles.density t.map _ t.point = b * Cycles.density t.map (field T ω) t.point
  rw [(good T _).value,(good T _).value,DeRham.Sample.read_scale,T.point_apply,h _ t.mem]
end Integral

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## Integrating Kähler differentials on arbitrary tame simplices -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open Hartshorne AlgebraicBundleLine SharpLN.LN Cycles.Chains
open scoped Topology
variable {m n : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] {S : Set (RealSpace m)}
    {V : R → RealSpace m → ℂ} (T : Hartshorne.Reads ℂ R S V)
namespace Integral
open MeasureTheory Filter
variable {X : Type} [TopologicalSpace X] (f : C(X,RealSpace m)) {U : Set X} (hu : f '' U ⊆ S)
abbrev selected (n : ℕ) := ↥((Cochains.active f U).pick n)
def read (ω : DeRham.Omega ℂ R n) (σ : selected f (U := U) n) := integrate (f.comp σ.val) (field T ω)

include hu in
theorem integrable (ω : DeRham.Omega ℂ R n) (σ : selected f (U := U) n) :
    IntegrableOn (Cycles.density (sample (f.comp σ.val)) (field T ω)) (Cycles.simplex n) := by
  obtain ⟨d,hd⟩ := σ.prop.2
  refine Cycles.simplex_integrable hd (sample_continuous _) ?_
  rintro x ⟨y,_,rfl⟩
  exact ((good T ω).smooth _ (hu ⟨_,σ.prop.1 _,rfl⟩)).continuousAt.continuousWithinAt

include hu in
theorem read_add (ω η : DeRham.Omega ℂ R n) (σ : selected f (U := U) n) :
    read T f (ω+η) σ = read T f ω σ + read T f η σ := by
  unfold read
  rw [(add T _ _).integral σ.prop.2 (fun x => hu ⟨_,σ.prop.1 x,rfl⟩)]
  exact integral_add (integrable T f hu ω σ) (integrable T f hu η σ)

include hu in
theorem read_smul (h : LinearValues (S := S) (V := V)) (b : ℂ)
    (ω : DeRham.Omega ℂ R n) (σ : selected f (U := U) n) :
    read T f (algebraMap ℂ R b • ω) σ = b * read T f ω σ := by
  unfold read
  rw [(smul T h _ _).integral σ.prop.2 (fun x => hu ⟨_,σ.prop.1 x,rfl⟩)]
  exact integral_const_mul _ _

include hu in
theorem read_d (ω : DeRham.Omega ℂ R n) (σ : selected f (U := U) (n+1)) :
    read T f (DeRham.d ℂ R n ω) σ =
    ∑ i, sign i * read T f ω ⟨face σ.val i,(Cochains.active f U).closed σ.prop i⟩ := by
  unfold read
  rw [(exterior T _).integral σ.prop.2 (fun x => hu ⟨_,σ.prop.1 x,rfl⟩),
    Stokes.face_stokes σ.prop.2 (fun x => (good T ω).smooth _ (hu ⟨_,σ.prop.1 x,rfl⟩))]
  rfl
end Integral

end SharpPeriods.AlgebraicBundleStokes


end

/-! ## The integration map on inhomogeneous forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleStokes

open AlgebraicBundleLine AlgebraicBundleForms SharpLN.LN Cycles.Chains
open scoped Topology
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
def Directions.complex (P : Directions ℂ R I) : AlgebraicBundleLine.Complex ℂ 0 :=
  unmarked (Forms.delta P.frame P.base) (fun v => Subtype.ext (Cartan.square P.commute v.val))

variable (P : Directions ℂ R I) {X : Type} [TopologicalSpace X] {m : ℕ}
    (f : C(X,RealSpace m)) (U : Set X)
structure Reading where
  V : R → RealSpace m → ℂ
  reads : Hartshorne.Reads ℂ R (f '' U) V
  linear : Integral.LinearValues (S := f '' U) (V := V)
  tangent : ∀ n (t : Intrinsic.Test (f '' U) n), P.Tangent (reads.sample t (Cycles.frame n))

namespace Reading
variable {P f U} (A : Reading P f U)
abbrev trace (w : Alt.Space I R) (n : ℕ) := Integral.field A.reads (P.represent n w)
def eval (w : Alt.Space I R) : (Cochains.active f U).Cochain :=
  fun n σ => Integral.read A.reads f (P.represent n w) σ

theorem density (w : Alt.Space I R) {n} (t : Intrinsic.Test (f '' U) n) :
    Cycles.density t.map (A.trace w n) t.point =
      (P.test (A.reads.sample t (Cycles.frame n))).pull w.val (List.ofFn id) :=
  ((Integral.good _ _).value t).trans (P.reads _ (A.tangent _ t) w)

def linearMap : Alt.Space I R →ₗ[ℂ] (Cochains.active f U).Cochain where
  toFun := A.eval
  map_add' u v := by
    funext n σ
    unfold eval Directions.represent
    simp only [Submodule.coe_add,map_add,Pi.add_apply]
    exact Integral.read_add A.reads _ Subset.rfl _ _ _
  map_smul' c u := by
    funext n σ
    change A.eval (c • u) n σ = c * A.eval u n σ
    rw [← IsScalarTower.algebraMap_smul R c]
    unfold eval Directions.represent
    simp only [Submodule.coe_smul,map_smul]
    exact Integral.read_smul A.reads _ Subset.rfl A.linear _ _ _

theorem differential (w : Alt.Space I R) (n : ℕ) :
    Stokes.Agrees (f '' U) (A.trace (Alt.delta P.frame w) (n+1))
      (Integral.field A.reads (DeRham.d ℂ R n (P.represent n w))) := by
  intro g x hg hx
  let t : Intrinsic.Test (f '' U) (n+1) := ⟨g,x,hg,hx⟩
  exact (A.density _ t).trans (((Integral.good _ _).value t).trans (P.deriv _ (A.tangent _ t) w)).symm

theorem zero (w : Alt.Space I R) : Stokes.Agrees (f '' U) (A.trace (Alt.delta P.frame w) 0) 0 := by
  intro g x hg hx
  let t : Intrinsic.Test (f '' U) 0 := ⟨g,x,hg,hx⟩
  refine (A.density _ t).trans ?_
  change (A.reads.point (g x) t.mem) 0 = 0
  rw [map_zero]

def map : Map P.complex (Cochains.active f U).total where
  f := A.linearMap
  chain w := by
    change Alt.Space I R at w
    funext n σ
    symm
    cases n with
    | zero => exact ((A.zero w).integral σ.prop.2 (fun x => ⟨_,σ.prop.1 x,rfl⟩)).trans (Stokes.integral_zero _)
    | succ n =>
      exact ((A.differential w n).integral σ.prop.2 (fun x => ⟨_,σ.prop.1 x,rfl⟩)).trans
        (Integral.read_d _ _ Subset.rfl _ σ)
end Reading

end SharpPeriods.AlgebraicBundleStokes
