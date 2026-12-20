module

public import PeriodRelativePotential.Raw

@[expose] public section

/-!
# Correcting a relative singular representative on every affine chart
-/

noncomputable section

namespace SharpPeriods.RelativePotential

open Set Function Filter CategoryTheory
open scoped Topology Classical
open Deligne DeligneComplex DeligneDiagram DeligneColumns AlgebraicBundleDiagram
open AlgebraicBundleSheet Cycles.Chains PureCup PureDisk
open scoped AffineRings
set_option autoImplicit false
variable {m : ℕ} (S : Rings ℂ (Cech.shape m)) (E : S.Presentation)
  {Y : TopCat.{0}} {M : Set Y} {U : Cech.Cover Y m} (T : U.Atlas M S.space)


abbrev compare := DeligneRational.comparison S.square (DeligneCech.resolves T 1)
abbrev period := (compare S T).toLinearMap.comp (S.graded E 1)
abbrev lift := DeligneComparison.lift S.square (DeligneCech.resolves T 1)
abbrev step := (PureForms.F S.abs 1 1).map (period S E T)

theorem lift_class (x : S.abs.H 1) :
    ∃ w,S.singular.cls (lift S T w)=S.comparison E x.val ∧ RepresentsForm (coeff w) (period S E T x) := by
  obtain ⟨w,r⟩ := DeligneRational.onto M 1 (period S E T x)
  have f := DeligneComparison.inverse S.square (DeligneCech.resolves T 1) w
  unfold DeligneRational.representing at f
  have j := congrArg Subtype.val ((compare S T).injective (f.trans r))
  refine ⟨w,?_,r ▸ evaluation w⟩
  let G := Evaluation.P S.space S.square
  change S.singular.cls (G.z 1 (lift S T w))=S.comparison E x.val at j
  have u : G.z 1 (lift S T w)=lift S T w := Subtype.ext (G.idem 1 _)
  rwa [u] at j

theorem residual (x : S.abs.H 1) (z : S.absolute.Z) (hz : S.absolute.cls z=x.val)
    (d : z.val∈PureForms.forms S.abs 1) :
    ∃ (f : Raw Y 1) (v : (PureReality.complex S E).E),RepresentsForm f (period S E T x) ∧
      (∀ i,((PureReality.complex S E).d v) i 0=0) ∧
      ∀ i,Cech.level i=0 → ∀ σ,AlgebraicBundleCompare.read (E i) univ 1 (z.val i 1) σ-
        f ((T.map i).comp σ.val)=(PureReality.complex S E).d v i 1 σ := by
  obtain ⟨w,hw,hf⟩ := lift_class S E T x
  let a := (S.integrate E).total
  let b := (S.restrict E).total
  have h : (PureReality.complex S E).cls (a.z z-b.z (lift S T w))=0 := by
    rw [map_sub,←a.cls,←b.cls,hz,hw,S.determines,sub_self]
  obtain ⟨v,hv⟩ := ((PureReality.complex S E).exact _).mp h
  refine ⟨_,v,hf,fun i => ?_,fun i hi σ => ?_⟩
  · funext σ
    rw [hv]
    change AlgebraicBundleCompare.read (E i) univ 0 (z.val i 0) σ-(lift S T w).val i 0 ⟨σ.val,_⟩=0
    rw [d i 0 (by norm_num),AlgebraicBundleCompare.zero,lift,DeligneComparison.off _ _ _ _ _ (.inr (by decide))]
    exact sub_self _
  rw [hv]
  change _=AlgebraicBundleCompare.read (E i) univ 1 (z.val i 1) σ-(lift S T w).val i 1 ⟨σ.val,_⟩
  rw [lift,DeligneComparison.bottom _ _ _ _ hi]
  rfl


end SharpPeriods.RelativePotential
