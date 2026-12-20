module

public import PeriodGeometricComparison.Chart
public import PeriodGeometricComparison.Domain

@[expose] public section

/-!
# A dense open of arithmetic comparisons in every regular realization
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open AlgebraicBundle GeometricPeriods GeometricDirect RelativeBetti.Geometric
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (g : GaussManin)

include g in
theorem open_near (W : Set S.left) (ho : IsOpen W) (hn : W.Nonempty) :
    ∃ U : Set S.left, IsOpen U ∧ U.Nonempty ∧ U ⊆ W ∧ ∀ x ∈ U, AffineArithmetic.Near D.F x := by
  obtain ⟨V,hV,he,h⟩ := selectable P.p P.i W hn
  obtain ⟨C,hc,hC⟩ := open_chart D.M (hV.inter ho) he
  have := hc
  let j : Schemes.affine C.ring ⟶ S := (Op.chart C.U).enter
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (Op.chart C.U).enter.left)
  have hj : range j.left = (C.U.val : Set S.left) := C.U.property.range_fromSpec
  obtain ⟨a,ha,hd⟩ := GeometricDirect.chart P.p P.i P.degree j
  obtain ⟨hs,hb⟩ := hd a dvd_rfl
  have := hs
  have : IsDomain (Schemes.Away a) := IsLocalization.Away.isDomain _ ha
  have : Smooth (Schemes.affine (Schemes.Away a)).hom := affine_smooth
  obtain ⟨B⟩ := hb P.degree le_rfl
  let f := Schemes.principal a ≫ j
  have : IsOpenImmersion f.left := inferInstanceAs (IsOpenImmersion ((Schemes.principal a).left ≫ j.left))
  have H : range f.left ⊆ V ∩ W := by
    rintro x ⟨y,rfl⟩
    exact hC (hj.subset (mem_range_self ((Schemes.principal a).left y)))
  let x : (Schemes.affine (Schemes.Away a)).left := (⟨⊥,inferInstance⟩ : PrimeSpectrum (Schemes.Away a))
  exact ⟨_,IsOpenImmersion.isOpen_range f.left,⟨_,mem_range_self x⟩,H.trans inter_subset_right,
    near P f (h _ H) B g D⟩

include g in
theorem global (hr : RegularSingular D.F) : WeylKatz.Bundle.Global D.F := by
  let A := {x | AffineArithmetic.Near D.F x}
  have hd : Dense (interior A) := by
    refine dense_iff_inter_open.mpr fun W hW he => ?_
    obtain ⟨V,hv,⟨x,hx⟩,ht,ha⟩ := open_near D g W hW he
    exact ⟨x,ht hx,interior_maximal ha hv hx⟩
  exact AffineArithmetic.dense D.F ⟨interior A,isOpen_interior⟩ hd hr fun _ hx => (interior_subset : interior A ⊆ A) hx

end SharpPeriods.GeometricComparison
