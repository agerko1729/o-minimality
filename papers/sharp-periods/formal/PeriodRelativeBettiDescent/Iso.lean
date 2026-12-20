module

public import PeriodRelativeBettiDescent.Support
public import PeriodRelativeBetti.Homotopy

@[expose] public section

/-!
# Integral homology isomorphisms from homotopy equivalences
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Descent

open scoped BigOperators

open Set CategoryTheory Cycles IntegralChains

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev induced (f : C(X,Y)) (n : ℕ) : IntegralChains.H X n ⟶ IntegralChains.H Y n :=
  (IntegralChains.singular n).map (TopCat.ofHom f)

def Preserves (f : C(X,Y)) := ∀ n, IsIso (induced f n)

theorem Preserves.bijective {f : C(X,Y)} (h : Preserves f) (n : ℕ) :
    Function.Bijective (induced f n) := (ConcreteCategory.isIso_iff_bijective _).mp (h n)

theorem homotopy_id (f : C(X,Y)) (g : C(Y,X)) (h : (g.comp f).Homotopic (ContinuousMap.id X))
    (n : ℕ) : induced f n ≫ induced g n = 𝟙 _ := by
  obtain ⟨q⟩ := h
  let H : TopCat.Homotopy (TopCat.ofHom f ≫ TopCat.ofHom g) (𝟙 _) := q
  exact ((IntegralChains.singular n).map_comp _ _).symm.trans
    ((H.congr_homologyMap_singularChainComplexFunctor Z n).trans ((IntegralChains.singular n).map_id _))

theorem homotopy (e : ContinuousMap.HomotopyEquiv X Y) : Preserves e.toFun :=
  fun n => ⟨⟨induced e.invFun n,homotopy_id _ _ e.left_inv n,homotopy_id _ _ e.right_inv n⟩⟩

theorem Preserves.comp {W : Type} [TopologicalSpace W] {g : C(Y,W)} {f : C(X,Y)}
    (hg : Preserves g) (hf : Preserves f) : Preserves (g.comp f) := by
  intro n
  have _ := hg n
  have _ := hf n
  rw [show induced (g.comp f) n = induced f n ≫ induced g n from (IntegralChains.singular n).map_comp _ _]
  infer_instance

end SharpPeriods.RelativeBetti.Descent
