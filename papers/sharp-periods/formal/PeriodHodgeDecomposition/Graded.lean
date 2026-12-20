module

public import PeriodHodgeDecomposition.Positive

@[expose] public section

/-!
# The polarized presentation on an actual weight quotient
-/

noncomputable section

open Set Filter Function Module Matrix SharpPeriods.Exponential
open scoped Classical Topology Matrix.Norms.Operator ComplexOrder

namespace SharpPeriods.Hodge.Decomposition

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n d : ℕ}

variable {l : ℕ} (L : Filtered V l) (i : Fin l)

abbrev lower := (L.W i.castSucc).comap (L.W i.succ).subtype
abbrev grade := L.W i.succ ⧸ lower L i
abbrev proj := (lower L i).mkQ

/-- Both the descending filtration and the form are read on
the actual subquotient of the weight filtration. -/
structure Induces (D : Pure (grade L i) n) : Prop where
  pairing : ∀ x y : L.W i.succ, L.form i x y = D.Q (proj L i x) (proj L i y)
  step : ∀ j ≤ n+1, ∀ x : L.W i.succ, x.val ∈ L.step i j ↔ proj L i x ∈ D.tail j

def Decomposed (depth : Fin l → ℕ) := ∀ i, ∃ D : Pure (grade L i) (depth i), Induces L i D

theorem presentation [FiniteDimensional ℂ V] {D : Pure (grade L i) n} (h : Induces L i D) :
    ∃ (d : ℕ) (s : Vec d →ₗ[ℂ] V), L.BasisMod i s ∧ Nonempty (L.Presentation i n s) := by
  let E := (Module.finBasis ℂ (grade L i)).equivFun.symm
  obtain ⟨F,hF⟩ := (proj L i).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (lower L i).mkQ_surjective)
  let u := F.comp E.toLinearMap
  let s := (L.W i.succ).subtype.comp u
  have eq (a) : proj L i (u a) = E a := LinearMap.congr_fun hF (E a)
  have ker (x : L.W i.succ) : proj L i x = 0 ↔ x.val ∈ L.W i.castSucc :=
    Submodule.Quotient.mk_eq_zero (lower L i)
  have basis : L.BasisMod i s := by
    refine ⟨fun a => (u a).property,fun a ha => E.map_eq_zero_iff.mp ?_,fun x hx => ?_⟩
    · rw [← eq]
      exact (ker _).mpr ha
    · let b : L.W i.succ := ⟨x,hx⟩
      let a := E.symm (proj L i b)
      refine ⟨a,(ker (b-u a)).mp ?_⟩
      rw [map_sub,eq,E.apply_symm_apply,sub_self]
  refine ⟨_,s,basis,⟨D.matrix E,D.project E,isUnit_of_mul_isUnit_left (D.definite E).isUnit,
    D.hermitian E,D.polarized E,?_,?_⟩⟩
  · intro a b
    rw [D.gram_eq]
    change _ = L.form i (u a).val (u b).val
    rw [h.pairing,eq,eq]
  · intro j hj a
    rw [D.project_space,← eq]
    exact (h.step j hj (u a)).symm

theorem decomposed [FiniteDimensional ℂ V] {depth : Fin l → ℕ} (h : Decomposed L depth) :
    L.Polarizable depth := by
  apply Filtered.polarizable_of_exists
  intro i
  obtain ⟨D,hd⟩ := h i
  exact presentation L i hd

end SharpPeriods.Hodge.Decomposition
