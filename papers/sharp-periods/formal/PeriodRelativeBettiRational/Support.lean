module

public import PeriodRelativeBettiRational.Constant

@[expose] public section

/-!
# The rational kernel of restriction is a retract
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

variable {X Y : TopCat.{0}} (i : Y ⟶ X)

theorem equal_of_unit (P : Image.Psh X) {L : Sh X}
    (f g : (forget X).obj ((Image.sheafify X).obj P) ⟶ L)
    (h : (preRes X).map (toSheafify (J X) P) ≫ (inc X).map f =
      (preRes X).map (toSheafify (J X) P) ≫ (inc X).map g) : f = g := by
  apply (cancel_epi ((commute X).app P).hom).mp
  apply ((sheafificationAdjunction (J X) ModQ).homEquiv _ L).injective
  change toSheafify (J X) _ ≫ (inc X).map (_ ≫ f) = toSheafify (J X) _ ≫ (inc X).map (_ ≫ g)
  erw [(inc X).map_comp _ f,(inc X).map_comp _ g,← Category.assoc _ _ ((inc X).map f),
    ← Category.assoc _ _ ((inc X).map g),exchange]
  exact h

theorem leave_comm : (forget X).map (Image.restrict i) ≫ (push i).map (leave Y) =
    leave X ≫ restrict i := by
  apply equal_of_unit (Image.scalars X)
  have he : (preRes X).map (toSheafify (J X) (Image.scalars X)) ≫
      (inc X).map ((forget X).map (Image.restrict i)) = (preRes X).map (Image.restriction i) :=
    ((preRes X).map_comp _ _).symm.trans (congrArg (preRes X).map (Image.restrict_comm i))
  erw [(inc X).map_comp (leave X) (restrict i),← Category.assoc _ _ ((inc X).map (restrict i)),
    leave_fac,Category.assoc (exit X),restrict_comm,← exit_comm]
  erw [(inc X).map_comp ((forget X).map (Image.restrict i)),← Category.assoc,he]
  rfl

theorem restrict_epi (hi : Topology.IsClosedEmbedding i) : Epi (restrict i) := by
  let h := Image.restrict_epi i hi
  have : Epi ((push i).map (leave Y)) := epi_of_epi_fac
    (((push i).map_comp _ _).symm.trans ((congrArg (push i).map (enter_leave Y)).trans ((push i).map_id _)))
  have he : Epi ((forget X).map (Image.restrict i)) := @Functor.map_epi _ _ _ _ (forget X) _ _ _ _ h
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (@epi_comp _ _ _ _ _ _ he _ this) (leave_comm i).symm

abbrev kerComp := PreservesKernel.iso (preRes X) (Image.restriction i)

def src : support i ⟶ (preRes X).obj (Image.supportPsh i) :=
  kernel.map _ _ _ _ (entry_comm i) ≫ (kerComp i).inv

def ret : (preRes X).obj (Image.supportPsh i) ⟶ support i :=
  (kerComp i).hom ≫ kernel.map _ _ _ _ (exit_comm i)

abbrev qI := kernel.ι (restriction i)
abbrev cI := (preRes X).map (kernel.ι (Image.restriction i))

theorem kerComp_ι : (kerComp i).hom ≫ kernel.ι _ = cI i :=
  kernelComparison_comp_ι _ _

theorem src_comm : src i ≫ cI i = qI i ≫ entry X := by
  unfold src
  erw [← kerComp_ι,Category.assoc,Iso.inv_hom_id_assoc,kernel.map, kernel.lift_ι]

theorem ret_comm : ret i ≫ qI i = cI i ≫ exit X := by
  unfold ret
  erw [Category.assoc,kernel.map, kernel.lift_ι,← Category.assoc,kerComp_ι]

theorem src_ret : src i ≫ ret i = 𝟙 _ := by
  apply (cancel_mono (qI i)).mp
  rw [Category.assoc,ret_comm,← Category.assoc,src_comm,Category.assoc,
    entry_exit,Category.comp_id,Category.id_comp]

end SharpPeriods.RelativeBetti.Rational
