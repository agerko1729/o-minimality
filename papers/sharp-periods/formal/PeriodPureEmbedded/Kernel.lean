module

public import PeriodPureEmbedded.Dense

@[expose] public section

/-! # Identifying closed subschemes from dense affine charts -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureEmbedded
open Schemes

variable {X Y Z:Space} (f:X⟶Z) (g:Y⟶Z) [IsClosedImmersion f.left] [IsClosedImmersion g.left]

omit [IsClosedImmersion f.left] [IsClosedImmersion g.left] in
theorem equal {U:Scheme} (u:U⟶X.left) (v:U⟶Y.left)
    [IsSchemeTheoreticallyDominant u] [IsSchemeTheoreticallyDominant v] (h:u ≫ f.left=v ≫ g.left) :
    f.left.ker=g.left.ker:=by
  have w:=congrArg Scheme.Hom.ker h
  rw [Scheme.Hom.ker_comp,Scheme.Hom.ker_comp,u.ker_eq_bot,v.ker_eq_bot,Scheme.IdealSheafData.map_bot,
    Scheme.IdealSheafData.map_bot] at w
  exact w

def cut (h:g.left.ker≤f.left.ker):X⟶Y:=
  Over.homMk (IsClosedImmersion.lift g.left f.left h) (by
    rw [←g.w,←Category.assoc,IsClosedImmersion.lift_fac,f.w])

omit [IsClosedImmersion f.left] in
theorem cut_map (h:g.left.ker≤f.left.ker):cut f g h ≫ g=f:=
  Over.OverMorphism.ext (IsClosedImmersion.lift_fac ..)

def identify (h:f.left.ker=g.left.ker):X≅Y where
  hom:=cut f g h.ge
  inv:=cut g f h.le
  hom_inv_id:=by
    have aux (a:X⟶Y) (b:Y⟶X) (u:a ≫ g=f) (v:b ≫ f=g) : a ≫ b=𝟙 X:=by
      have w:(a ≫ b) ≫ f=𝟙 X ≫ f:=by rw [Category.assoc,v,u,Category.id_comp]
      apply Over.OverMorphism.ext
      apply (cancel_mono f.left).mp
      exact congrArg Over.Hom.left w
    exact aux _ _ (cut_map f g h.ge) (cut_map g f h.le)
  inv_hom_id:=by
    have aux (a:Y⟶X) (b:X⟶Y) (u:a ≫ f=g) (v:b ≫ g=f) : a ≫ b=𝟙 Y:=by
      have w:(a ≫ b) ≫ g=𝟙 Y ≫ g:=by rw [Category.assoc,v,u,Category.id_comp]
      apply Over.OverMorphism.ext
      apply (cancel_mono g.left).mp
      exact congrArg Over.Hom.left w
    exact aux _ _ (cut_map g f h.le) (cut_map f g h.ge)

end SharpPeriods.PureEmbedded
