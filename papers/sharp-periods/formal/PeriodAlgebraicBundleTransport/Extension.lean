module

public import PeriodAlgebraicBundleTransport.Weighted

@[expose] public section

/-! # Analytic coefficient extensions on a locus -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleGM AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleCompare
open AlgebraicBundleRelative AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase
attribute [local instance] SmoothDescent.scalar
open Weighted DeRham Filter Cycles.Chains
open scoped Topology AffineRings
variable {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    {E : Emb R} {U : Set (Pt R)} {J : Emb B} {V : Set (Pt B)}

structure Extension (E : Emb R) (U : Set (Pt R)) where
  L : Type
  [ring : CommRing L]
  [algebra : Algebra ℂ L]
  c : R →ₐ[ℂ] L
  value : L → E.Ambient → ℂ
  reading : Hartshorne.Reads ℂ L ((frame E).map '' U) value
  above : ∀ x ∈ U,∀ a,value (c a) (E.store x) = x a
attribute [instance] Extension.ring Extension.algebra

namespace Extension
variable (M : Extension E U)
abbrev test (n) := Intrinsic.Test ((frame E).map '' U) n
abbrev take {n} (t : test (E := E) (U := U) n) := M.reading.sample t (Cycles.frame n)
abbrev eval (x : Pt R) (a) := M.value a (E.store x)
def read (n) (v : Omega ℂ M.L n) (σ : simplex E U n) := Integral.read M.reading (frame E).map v σ
theorem scalars : Integral.LinearValues (S := (frame E).map '' U) (V := M.value) := by
  rintro _ ⟨x,hx,rfl⟩ c
  change M.value _ (E.store x) = c
  rw [← M.c.commutes,M.above x hx,x.commutes];rfl
theorem scale {n} (v : Omega ℂ M.L n) (b : ℂ) (σ : simplex E U n) :
    M.read n (b • v) σ = b * M.read n v σ := by
  rw [← IsScalarTower.algebraMap_smul M.L b]
  exact Integral.read_smul _ _ Subset.rfl M.scalars _ _ _
theorem zero {n} (σ : simplex E U n) : M.read n 0 σ = 0 := by
  simpa only [zero_smul,zero_mul] using M.scale 0 0 σ
def send : Map (absolute M.L) (cochains E U) where
  f := {
    toFun v n σ := M.read n (v n) σ
    map_add' _ _ := funext fun n => funext fun σ => Integral.read_add _ _ Subset.rfl _ _ σ
    map_smul' b v := funext fun n => funext fun σ => M.scale (v n) b σ }
  chain v := by
    funext n σ;cases n with
    | zero => exact (M.zero σ).symm
    | succ k => exact (Integral.read_d _ _ Subset.rfl _ σ).symm
def weigh (a : M.L) : Ω R →ₗ[ℂ] (cochains E U).E := M.send.f.comp (Weighted.lift M.c a)
theorem null (v : Ω M.L) (h : ∀ n (t : test (E := E) (U := U) n),at' (M.take t) v=0) :
    M.send.f v = 0 := by
  funext n σ
  have e : Stokes.Agrees ((frame E).map '' U) (Integral.field M.reading (v n)) 0 := by
    intro g x hg hx
    let t : test (E := E) (U := U) n := ⟨g,x,hg,hx⟩
    exact ((Integral.good M.reading _).value t).trans (h n t)
  exact (e.integral σ.prop.2 (fun x => ⟨_,σ.prop.1 x,rfl⟩)).trans (MeasureTheory.integral_zero _ _)
abbrev pure (E : Emb R) (U : Set (Pt R)) : Extension E U where
  L := R
  c := AlgHom.id ℂ R
  value := E.value
  reading := readAlg E U
  above x _ a := E.value_store a x
theorem single (E : Emb R) (U : Set (Pt R)) (b : ℂ) (v : Ω R) :
    (pure E U).weigh (algebraMap ℂ R b) v = b • (AlgebraicBundleCompare.integrate E U).f v := by
  have hv : toForm (AlgHom.id ℂ R) v = v := funext fun n => pull_id n (v n)
  change (AlgebraicBundleCompare.integrate E U).f (algebraMap ℂ R b • toForm (AlgHom.id ℂ R) v) = _
  rw [hv,IsScalarTower.algebraMap_smul R b v];exact map_smul _ _ _
end Extension

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Naturality for weighted integrals on arbitrary compatible loci -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleGM AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleCompare
open AlgebraicBundleRelative AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase
open Weighted DeRham Filter Cycles.Chains
open scoped Topology AffineRings
variable {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    {E : Emb R} {U : Set (Pt R)} {J : Emb B} {V : Set (Pt B)}

namespace Extension
variable (M : Extension E U) (N : Extension J V) (g : R →ₐ[ℂ] B)
theorem natural {n} (v : Ω R) (σ : simplex E U n) (τ : simplex J V n)
    (hg : ∀ z, σ.val z = pre g (τ.val z)) (a : M.L) (b : N.L)
    (hw : ∀ z, M.eval (σ.val z) a = N.eval (τ.val z) b) :
    N.weigh b (toForm g v) n τ = M.weigh a v n σ := by
  obtain ⟨_,hs⟩ := σ.prop.2
  obtain ⟨_,ht⟩ := τ.prop.2
  apply MeasureTheory.integral_congr_ae
  filter_upwards [MeasureTheory.ae_restrict_of_ae (Cycles.analytic_ae hs),
    MeasureTheory.ae_restrict_of_ae (Cycles.analytic_ae ht),
    MeasureTheory.ae_restrict_mem (Cycles.compact_simplex n).isClosed.measurableSet] with x hx hy he
  let s : Intrinsic.Test ((frame E).map '' U) n :=
    ⟨sample ((frame E).map.comp σ.val),x,hx he,Eventually.of_forall fun y => ⟨_,σ.prop.1 _,rfl⟩⟩
  let t : Intrinsic.Test ((frame J).map '' V) n :=
    ⟨sample ((frame J).map.comp τ.val),x,hy he,Eventually.of_forall fun y => ⟨_,τ.prop.1 _,rfl⟩⟩
  have eq (u : R) : N.value (N.c (g u)) ∘ t.map = M.value (M.c u) ∘ s.map := by
    funext z
    change N.value _ (J.store (τ.val _)) = M.value _ (E.store (σ.val _))
    rw [N.above _ (τ.prop.1 _),M.above _ (σ.prop.1 _),hg];rfl
  have h : ((N.take t).comp N.c).comp g = (M.take s).comp M.c := by
    apply Sample.ext
    · intro u
      change (N.take t).point (N.c (g u)) = (M.take s).point (M.c u)
      rw [Hartshorne.Reads.point_apply,Hartshorne.Reads.point_apply]
      exact congrFun (eq u) x
    intro u i
    change fderiv ℝ (N.value (N.c (g u)) ∘ t.map) x _ = fderiv ℝ (M.value (M.c u) ∘ s.map) x _
    rw [eq]
  have hb : (M.take s).point a = (N.take t).point b := by
    rw [Hartshorne.Reads.point_apply,Hartshorne.Reads.point_apply]
    exact hw _
  refine ((Integral.good _ _).value t).trans (Eq.trans ?_ ((Integral.good _ _).value s).symm)
  change at' (N.take t) (Weighted.lift N.c b (toForm g v)) = at' (M.take s) (Weighted.lift M.c a v)
  rw [lifted,lifted,Weighted.natural,h,hb]
end Extension

end SharpPeriods.AlgebraicBundleTransport
