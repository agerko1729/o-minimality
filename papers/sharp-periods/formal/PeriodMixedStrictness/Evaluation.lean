module

public import PeriodRationalHodge

@[expose] public section

/-!
# Evaluation of split algebraic subbundles and restriction to smaller affine opens
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)
  (x : Schemes.Point S) (U : Op S) (h : x ∈ Op.locus U) (X : Part D.M)

def read : Op.sections U D.M →+ MixedComparison.V P x where
  toFun a := D.identify.sectionClass a x
  map_zero' := by
    unfold Comparison.sectionClass
    rw [← map_zero (D.identify.toDR x).symm]
    apply congrArg
    exact LinearMap.ext fun b => by
      change b.eval 0 = 0
      rw [Dual.eq_germ _ _ h,map_zero,map_zero]
  map_add' a b := by
    unfold Comparison.sectionClass
    rw [← map_add]
    apply congrArg
    exact LinearMap.ext fun t => by
      change t.eval (a+b) = t.eval a + t.eval b
      simp only [Dual.eq_germ _ _ h,map_add]

theorem constant (c : ℂ) (s : Op.sections U D.M) :
    read D x U h (algebraMap ℂ (Op.ring U) c • s) = c • read D x U h s := by
  change (D.identify.toDR x).symm _ = c • (D.identify.toDR x).symm _
  rw [← map_smul]
  apply congrArg
  refine LinearMap.ext fun t => ?_
  change t.eval _ = c * t.eval s
  have e := Dual.linear t U h (fun _ : Unit => algebraMap ℂ (Op.ring U) c) (fun _ => s)
  simpa only [Fintype.sum_unique,Op.value_eq U _ h,AlgHom.commutes,Algebra.algebraMap_self_apply] using e

theorem belongs {s : Op.sections U D.M} (he : s ∈ X.sections U) :
    read D x U h s ∈ X.space D.identify x := (MixedComparison.flag_iff D X s).mp he x h

theorem cut {U' : Op S} (e : U'.val ≤ U.val) (h' : x ∈ Op.locus U') (v : Op.sections U D.M) :
    read D x U' h' (Stalk.cut D.M e v) = read D x U h v :=
  congrArg (D.identify.toDR x).symm (LinearMap.ext fun b => b.restrict e h' v)

theorem cuts {U' : Op S} (e : U'.val ≤ U.val) {v : Op.sections U D.M}
    (hv : v ∈ X.sections U) : Stalk.cut D.M e v ∈ X.sections U' := by
  obtain ⟨u,rfl⟩ := hv
  exact ⟨Stalk.cut X.N e u,(Map.cut _ _ _).symm⟩

theorem sections (B : Frame.Basis X.N U.val) (v : MixedComparison.V P x) (hv : v ∈ X.space D.identify x) :
    ∃ a ∈ X.sections U, read D x U h a = v := by
  rw [Part.space,Map.Frame.spans X.i x D.identify B h] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact ⟨_,⟨B.frame le_rfl i,rfl⟩,rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add a b _ _ e f =>
    obtain ⟨u,hu,rfl⟩ := e
    obtain ⟨w,hw,rfl⟩ := f
    exact ⟨_,Submodule.add_mem _ hu hw,map_add _ _ _⟩
  | smul c a _ e =>
    obtain ⟨u,hu,rfl⟩ := e
    exact ⟨_,Submodule.smul_mem _ _ hu,constant D x U h c u⟩

end SharpPeriods.MixedStrictness
