module

public import PeriodArithmeticPullback.Comparison

@[expose] public section

/-!
# Comparison on the image of an open immersion
-/

namespace SharpPeriods.ArithmeticPullback

open Set Function Filter AlgebraicBundle AffineArithmetic

set_option autoImplicit false

noncomputable section

/-!
## Comparing a chart with an arithmetic bundle over another base
-/

section pbRegion

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
open CategoryTheory
open scoped AffineArithmetic
variable [Smooth X.hom] [Smooth Y.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
variable (C : Chart M) (D : Chart N) (f : C.ring →ₐ[ℂ] D.ring)

omit [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] in
theorem identify (hF : WeylKatz.Bundle.Global F) (a : Identifies F G (base C f) (inclusion D)) :
    Realized D G := by
  obtain ⟨Q,_⟩ := IntegralModels.chart C F hF finite_empty
  let R := coframe D.coordinates
  let B := FreeConnection.model R (connection C f F)
  have hb : WeylKatz.Bundle.Global B := global _ _ f R (chart_global C F ⟨Q⟩)
  let b := compare (affine C f R F) (restricted D G) a
  exact ⟨_,inferInstance,inferInstance,B,hb,⟨b⟩⟩

omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem inclusion_eq (x : Schemes.Point (FreeConnection.space C.ring)) :
    inclusion C x = Schemes.along (Op.chart C.U).enter x := by
  change Schemes.specMap ((Schemes.algebraMapOf x).comp (AlgHom.id ℂ _)) ≫ _ = _
  rw [AlgHom.comp_id,Schemes.spec_recover];rfl

end pbRegion

/-!
## Comparison on the image of an open immersion
-/

section pbCover

open scoped Classical Topology AlgebraicGeometry Schemes
open AlgebraicGeometry
variable {X Y : Schemes.Space} {M : X.left.Modules} {N : Y.left.Modules}
  {F : Connection M} {G : Connection N}
open CategoryTheory
open scoped AffineArithmetic
variable [Smooth X.hom] [Smooth Y.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
variable (i : X ⟶ Y) [IsOpenImmersion i.left]

theorem charts (x : X.left) :
    ∃ (C : Chart M) (D : Chart N) (f : C.ring →ₐ[ℂ] D.ring), i.left x ∈ D.U.val ∧
      Schemes.along i ∘ base C f = inclusion D := by
  obtain ⟨C,hx,_⟩ := shrink M ⊤ x (by trivial)
  let j : Schemes.affine C.ring ⟶ X := (Op.chart C.U).enter
  have hj : range j.left = C.U.val := C.U.property.range_fromSpec
  have : IsOpenImmersion j.left := (Op.chart C.U).opened
  let k := j ≫ i
  have : IsOpenImmersion k.left := by change IsOpenImmersion (j.left ≫ i.left); infer_instance
  have hi : i.left x ∈ k.left.opensRange := by
    obtain ⟨z,hz⟩ := hj.symm.subset hx
    exact ⟨z,congrArg i.left hz⟩
  obtain ⟨D,hD,hd⟩ := shrink N k.left.opensRange (i.left x) hi
  let l : Schemes.affine D.ring ⟶ Y := (Op.chart D.U).enter
  have hl : range l.left = D.U.val := D.U.property.range_fromSpec
  have h : range l.left ⊆ range k.left := by rw [hl,← k.left.coe_opensRange]; exact hd
  let f := Schemes.algebraMapOf (Schemes.lift k l h)
  have he : Schemes.specMap f ≫ j ≫ i = l := by
    rw [show Schemes.specMap f = _ from Schemes.spec_recover _]
    exact Schemes.lift_fac k l h
  refine ⟨C,D,f,hD,funext fun y => ?_⟩
  rw [Function.comp_apply,base_eq,inclusion_eq]
  change (y ≫ Schemes.specMap f ≫ j) ≫ i = y ≫ l
  rw [Category.assoc,Category.assoc,he]

theorem charted (e : Identifies F G id (Schemes.along i)) (hf : WeylKatz.Bundle.Global F)
    (x : Y.left) (hx : x ∈ i.left.opensRange) : Near G x := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨C,D,f,hx,he⟩ := charts (M := M) (N := N) i y
  refine ⟨D,hx,identify C D f hf ?_⟩
  rw [← he]
  exact e.comp (base C f) (continuous C f)

theorem dense (hi : DenseRange i.left) (e : Identifies F G id (Schemes.along i))
    (hf : WeylKatz.Bundle.Global F) (hg : RegularSingular G) : WeylKatz.Bundle.Global G :=
  AffineArithmetic.dense G i.left.opensRange hi hg (charted i e hf)

end pbCover

end
end SharpPeriods.ArithmeticPullback
