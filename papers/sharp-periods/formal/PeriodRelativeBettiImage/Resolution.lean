module

public import PeriodRelativeBettiImage.Concentrated
public import PeriodRelativeBettiImage.Point
public import PeriodRelativeBettiImage.LocalIso
public import PeriodDerivedImage.Nat

@[expose] public section

/-!
# The relative singular resolution of the kernel of restriction
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite

variable {X Y : TopCat.{0}} (i : Y ⟶ X) {U : Opens X} (x : U)

theorem point_quasi (K : Adapted (range i) x.val U) : QuasiIso ((on U).map (start i)) := by
  let f := (on U).map (start i)
  let L := (on U).obj ((single (Psh X) sh 0).obj (supportPsh i))
  have hL (n : ℕ) : IsZero (L.X (n+1)) :=
    (sections U).map_isZero (isZero_single_obj_X sh 0 (supportPsh i) (n+1) (by omega))
  have he : f.f 0 = ModuleCat.ofHom (fill i U 0) :=
    NatTrans.congr_app (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (augment i) (augment_d i)) (op U)
  refine ⟨fun j => ?_⟩
  cases j with
  | zero =>
    refine zero_quasi f (hL 0) ?_ ?_
    · rw [he]
      exact fill_inj i U 0 x
    · rw [he]
      exact exact_at_zero i x K
  | succ n => exact positive_quasi f n (hL n) (exact_positive i x K n)

/-- The map from the kernel in degree zero is the sheafification
of the cochain that evaluates a constant on each point simplex. -/
def identifyStart : (DerivedImage.atNatZero X).obj (Limits.kernel (restrict i)) ≅
    (sheafN X).obj ((single (Psh X) sh 0).obj (supportPsh i)) :=
  (DerivedImage.atNatZero X).mapIso (kernelIso i).symm ≪≫
    ((singleMapHomologicalComplex (sheafify X) sh 0).app (supportPsh i)).symm

def resolution : (DerivedImage.atNatZero X).obj (Limits.kernel (restrict i)) ⟶ resolved (range i) :=
  (identifyStart i).hom ≫ (sheafN X).map (start i)

theorem resolution_quasi (h : Basis (range i)) : QuasiIso (resolution i) := by
  have hu : QuasiIso ((sheafN X).map (start i)) := by
    refine local_quasi _ fun x U hx => ?_
    obtain ⟨V,ho,hx,hl,⟨K⟩⟩ := h x U (U.2.mem_nhds hx)
    exact ⟨⟨V,ho⟩,hx,hl,point_quasi i (U := ⟨V,ho⟩) ⟨x,hx⟩ K⟩
  exact quasiIso_comp (identifyStart i).hom ((sheafN X).map (start i))
    (hφ := iso_quasi (identifyStart i)) (hφ' := hu)

end SharpPeriods.RelativeBetti.Image
