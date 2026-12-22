module

public import Speissegger.Example.Question
public import Speissegger.Answer.Interval

/-! # The unit square and its two open sides are allowed regions -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Example
open Question
set_option autoImplicit false


open FirstOrder.Language

private def read₂ := (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod
  (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ)

private lemma described {A : Set Plane} (h : (univ : Set ℝ).Definable inputLanguage (read₂ ⁻¹' A)) :
    Described A := by
  refine ⟨2,_,read₂,h,?_⟩
  ext z
  exact ⟨fun h => ⟨![z.1,z.2],h,rfl⟩,fun ⟨_,h,he⟩ => he ▸ h⟩

private def valueTerm (a : ℝ) : inputLanguage.Term (Fin 2) := .func (Operation.constant a) Fin.elim0

private lemma less (t u : inputLanguage.Term (Fin 2)) :
    (univ : Set ℝ).Definable inputLanguage {v | t.realize v < u.realize v} := by
  let R : inputLanguage.Relations 2 := Predicate.less
  apply Set.Definable.mono (B := univ) (A := ∅) _ (empty_subset _)
  refine empty_definable_iff.mpr ⟨R.formula₂ t u,?_⟩
  ext v
  simp only [mem_ofPred_eq,Formula.realize_rel₂]
  rfl

private lemma one (i : Fin 2) : (univ : Set ℝ).Definable inputLanguage {v : Fin 2 → ℝ | v i = 1} := by
  apply Set.Definable.mono (B := univ) (A := ∅) _ (empty_subset _)
  refine empty_definable_iff.mpr ⟨(Term.var i).equal (valueTerm 1),?_⟩
  ext v
  simp only [mem_ofPred_eq,Formula.realize_equal]
  rfl

private lemma inside (i : Fin 2) : (univ : Set ℝ).Definable inputLanguage {v : Fin 2 → ℝ | v i ∈ unit} :=
  (less (valueTerm 0) (.var i)).inter (less (.var i) (valueTerm 1))

theorem square_described : Described square := described ((inside 0).inter (inside 1))

theorem sides_described : Described sides :=
  described (((inside 0).inter (one 1)).union ((one 0).inter (inside 1)))

theorem disjoint_square : Disjoint sides square := by
  apply disjoint_left.mpr
  rintro p (⟨_,hy⟩ | ⟨hx,_⟩) h
  · exact h.2.2.ne hy
  exact h.1.2.ne hx

theorem square_homeo : Nonempty (Plane ≃ₜ square) := by
  have hi : openInterval unit := ⟨isOpen_Ioo,ordConnected_Ioo,nonempty_Ioo.mpr zero_lt_one⟩
  obtain ⟨e⟩ := hi.homeo
  exact ⟨(e.prodCongr e).trans (Homeomorph.Set.prod unit unit).symm⟩

end Speissegger.Example
