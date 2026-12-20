module

public import PeriodRelativeBettiImage.Constant
public import PeriodRelativeBettiImage.Coordinates

@[expose] public section

/-!
# Augmentation by relative constants in degree zero
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits Cycles.Chains HomologicalComplex Opposite TopologicalSpace

variable {X Y : TopCat.{0}} (i : Y ⟶ X) (U : Opens X) (n : ℕ)

abbrev parameters := sectionAt (supportPsh i) U

theorem scalar_values (v : parameters i U) :
    ∃ a : co (range i) U n, ∀ σ, value (range i) a σ = scalarAt i U v := by
  apply values
  intro σ h
  obtain ⟨y,hy⟩ := h (.single 0)
  exact (scalar_range i U _).mp ⟨v,rfl⟩ y (show i y ∈ U by rw [hy];exact (σ _).2)

def scal (v : parameters i U) := (scalar_values i U n v).choose

theorem scal_value (v : parameters i U) (σ : Simp U n) :
    value (range i) (scal i U n v) σ = scalarAt i U v :=
  (scalar_values i U n v).choose_spec σ

def fill : parameters i U →ₗ[ℂ] co (range i) U n where
  toFun := scal i U n
  map_add' v w := by
    refine value_ext _ fun σ => ?_
    change value _ _ σ = value _ (scal i U n v) σ + value _ (scal i U n w) σ
    simp only [scal_value,map_add]
  map_smul' a v := by
    refine value_ext _ fun σ => ?_
    change value _ _ σ = a • value _ (scal i U n v) σ
    simp only [scal_value,map_smul]

theorem fill_inj (x : U) : Function.Injective (fill i U n) := by
  intro a b hab
  let σ : Simp U n := .const _ x
  exact scalar_inj i U ((scal_value i U n a σ).symm.trans
    ((congrArg (fun z => value (range i) z σ) hab).trans (scal_value i U n b σ)))

def signs (k : ℕ) := ∑ j : Fin k, Cycles.Chains.sign j

theorem signs_next (k : ℕ) : signs (k+1) = 1 - signs k := by
  simp [signs,Fin.sum_univ_succ,Cycles.Chains.sign,pow_succ,sub_eq_add_neg]

theorem d_scal (v : parameters i U) (σ : Simp U (n+1)) :
    value (range i) (d (range i) n (n+1) (scal i U n v)) σ =
      signs (n+2) * (show ℂ from scalarAt i U v) := by
  rw [value,d_test,boundary_atom,map_sum]
  simp only [map_smul,smul_eq_mul]
  change ∑ j, _ * value (range i) (scal i U n v) (face σ j) = _
  simp only [scal_value,signs,Finset.sum_mul]

def augment : supportPsh i ⟶ (pre (range i)).X 0 where
  app W := ModuleCat.ofHom (fill i W.unop 0)
  naturality V W f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => value_ext (range i) fun σ => ?_
    change value _ (scal i _ _ _) σ = value _ (res (range i) (leOfHom f.unop) 0 (scal i V.unop 0 a)) σ
    rw [res_value,scal_value,scal_value]
    exact ConcreteCategory.congr_hom ((kernel.ι (restriction i)).naturality f) a

theorem augment_d : augment i ≫ (pre (range i)).d 0 1 = 0 := by
  refine NatTrans.ext (funext fun W => ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
  refine value_ext (range i) fun σ => ?_
  change value _ (d _ 0 1 (scal i W.unop 0 a)) σ = 0
  rw [d_scal]
  simp [signs,Fin.sum_univ_two,Cycles.Chains.sign]

def start : (single (Psh X) sh 0).obj (supportPsh i) ⟶ pre (range i) :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨augment i,augment_d i⟩

end SharpPeriods.RelativeBetti.Image
