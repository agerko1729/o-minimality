module

public import PeriodGraphProduct

@[expose] public section

/-!
# The product projection and algebraic graphs on complex points
-/

noncomputable section

namespace SharpPeriods.ProjectiveMotion

open Set Function Filter CategoryTheory AlgebraicGeometry
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneTerms (Pure)
open DeligneCech (points)
open PureAtlas (structureMap)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {S X A Z : Space} {n : ℕ}


open Schemes (pull join)
abbrev ambient (S X : Space) := pull (structureMap S) (structureMap X)
abbrev base (S X : Space) := Schemes.pr₁ (structureMap S) (structureMap X)
abbrev target (S X : Space) := Schemes.pr₂ (structureMap S) (structureMap X)
theorem total (x : Z ⟶ S) (y : Z ⟶ X) : x ≫ structureMap S=y ≫ structureMap X :=
  Over.OverMorphism.ext (x.w.trans y.w.symm)

def product (S X : Space) : Point (ambient S X) ≃ₜ Point S × Point X :=
  (Schemes.pullHomeo _ _).trans
    { toFun := Subtype.val
      invFun := fun z => ⟨z,total _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }

abbrev graph (b : S ⟶ X) : S ⟶ ambient S X := join _ _ (𝟙 S) b (total _ _)

theorem fst (b : S ⟶ X) : graph b ≫ base S X=𝟙 S := Schemes.join_fst _ _ _ _ _
theorem snd (b : S ⟶ X) : graph b ≫ target S X=b := Schemes.join_snd _ _ _ _ _
theorem components (b : S ⟶ X) (x : Point S) : product S X (along (graph b) x)=(x,along b x) := by
  change ((x ≫ graph b) ≫ base S X,(x ≫ graph b) ≫ target S X)=_
  rw [Category.assoc,Category.assoc,fst,snd,Category.comp_id];rfl

instance closed [IsSeparated X.hom] (b : S ⟶ X) : IsClosedImmersion (graph b).left := by
  have : IsSeparated (base S X).left :=
    inferInstanceAs (IsSeparated (Limits.pullback.fst S.hom X.hom))
  have : IsClosedImmersion ((graph b).left ≫ (base S X).left) := by
    rw [show (graph b).left ≫ (base S X).left=𝟙 S.left from congrArg Over.Hom.left (fst b)]
    infer_instance
  exact IsClosedImmersion.of_comp _ (base S X).left

theorem proper [IsProper X.hom] : IsProper (base S X).left :=
  inferInstanceAs (IsProper (Limits.pullback.fst S.hom X.hom))

theorem finite [LocallyOfFiniteType S.hom] [IsProper X.hom] : LocallyOfFiniteType (ambient S X).hom := by
  have := proper (S:=S) (X:=X)
  rw [←(base S X).w];infer_instance

theorem compact [CompactSpace S.left] [IsProper X.hom] : CompactSpace (ambient S X).left := by
  have := proper (S:=S) (X:=X)
  exact QuasiCompact.compactSpace_of_compactSpace (base S X).left

end SharpPeriods.ProjectiveMotion
