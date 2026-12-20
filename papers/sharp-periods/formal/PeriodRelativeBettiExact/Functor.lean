module

public import PeriodRelativeBettiExact.Lifting
public import PeriodPerverseMorphisms.Functor

@[expose] public section

/-!
# Unital and compositional lifting of rational operations to differential modules
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

namespace Operation

variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Position S}
  {hp : Local.Stable P.space} {hq : Local.Stable Q.space} {hr : Local.Stable R.space}
  {d : ℤ} (f : Operation P Q) (g : Operation Q R)
  (A : P.Module hp d) (B : Q.Module hq d) (C : R.Module hr d)

theorem detects : PerverseMorphisms.focus A B (f.lift A B) =
    (Perverse.derivedExtension (Image.space S)).map f.perverse :=
  (cancel_mono B.comparison.hom).mp ((PerverseMorphisms.square A B _).trans (f.compares A B))

private theorem preserves {X Y : Type*} [Category X] [Category Y] (F : X ⥤ Y) {U V W : X} {L M N : Y}
    (a : L ≅ F.obj U) (b : M ≅ F.obj V) (c : N ≅ F.obj W) (u : U ⟶ V) (v : V ⟶ W) :
    PerverseMorphisms.Change.send F a c (u ≫ v) =
      PerverseMorphisms.Change.send F a b u ≫ PerverseMorphisms.Change.send F b c v := by
  simp only [PerverseMorphisms.Change.send,Functor.map_comp,Category.assoc,Iso.inv_hom_id_assoc]

private theorem unital {X Y : Type*} [Category X] [Category Y] (F : X ⥤ Y) {U : X} {L : Y}
    (a : L ≅ F.obj U) : PerverseMorphisms.Change.send F a a (𝟙 _) = 𝟙 _ := by
  simp only [PerverseMorphisms.Change.send,CategoryTheory.Functor.map_id,Category.id_comp,Iso.hom_inv_id]

theorem perverse_comp :
    (f.comp g).perverse (hp := hp) (hq := hr) (d := d) =
      f.perverse (hq := hq) ≫ g.perverse (hp := hq) :=
  (congrArg (PerverseMorphisms.qMap (P.pair hp) (R.pair hr) d) (f.compose g)).trans
    (preserves _ _ (PerverseMorphisms.atQ (Q.pair hq) d) _ _ _)

theorem perverse_id :
    (id P).perverse (hp := hp) (hq := hp) (d := d) = 𝟙 _ :=
  (congrArg (PerverseMorphisms.qMap (P.pair hp) (P.pair hp) d) (identity P)).trans (unital _ _)

theorem lift_comp :
    (f.comp g).lift A C = PerverseMorphisms.comp (f.lift A B) (g.lift B C) := by
  apply (PerverseMorphisms.bijective A C).1
  rw [detects,PerverseMorphisms.focus_comp A B C,detects,detects,perverse_comp (hq := hq),Functor.map_comp]

theorem lift_id : (id P).lift A A = PerverseMorphisms.id A.L.connection := by
  apply (PerverseMorphisms.bijective A A).1
  rw [detects,PerverseMorphisms.focus_id,perverse_id,CategoryTheory.Functor.map_id]

end Operation

end SharpPeriods.RelativeBetti.LongExact
