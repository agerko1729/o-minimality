module

public import PeriodCurveTest.Trait
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.RingTheory.Algebraic.Cardinality

@[expose] public section

/-!
# Changing the field of constants while fixing a finite presentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open Cardinal

variable {k F L : Type} [Field k] [Field F] [Field L]
  [Algebra k F] [Algebra k L] [IsAlgClosed F] [IsAlgClosed L]

/-- Classification of uncountable algebraically closed fields
over a common countable field of definition. -/
theorem fixed_field (hk : #k ≤ ℵ₀) (hu : ℵ₀ < #F) (he : #F = #L) :
    Nonempty (F ≃ₐ[k] L) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis k L
  have h := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hk hu
  have g := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hk (he ▸ hu)
  obtain ⟨e⟩ := Cardinal.eq.mp (h.symm.trans (he.trans g))
  let A := Algebra.adjoin k (Set.range (Subtype.val : s → F))
  let B := Algebra.adjoin k (Set.range (Subtype.val : t → L))
  let : IsAlgClosure A F := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let : IsAlgClosure B L := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let u : A ≃ₐ[k] B := hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv k e).trans ht.1.aevalEquiv)
  let E := IsAlgClosure.equivOfEquiv F L u.toRingEquiv
  refine ⟨{ E with commutes' := fun c => ?_ }⟩
  change E (algebraMap A F (algebraMap k A c)) = algebraMap B L (algebraMap k B c)
  exact (IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _).trans (congrArg (algebraMap B L) (u.commutes c))

variable [Algebra F L]

/-- The isomorphism agrees with the initial embedding on any
specified finite set, which can include every coefficient in a
presentation of an affine scheme and its connection. -/
theorem fixed_constants (hu : ℵ₀ < #F) (he : #L ≤ #F) (s : Finset F) :
    ∃ e : F ≃+* L, ∀ c ∈ s, e c = algebraMap F L c := by
  let K := Subfield.closure (s : Set F)
  have hk : #K ≤ ℵ₀ := (Subfield.cardinalMk_closure_le_max _).trans (max_le mk_le_aleph0 le_rfl)
  let : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  obtain ⟨e⟩ := fixed_field hk hu (le_antisymm (mk_le_of_injective (algebraMap F L).injective) he)
  exact ⟨e.toRingEquiv,fun c hc => e.commutes ⟨c,Subfield.subset_closure hc⟩⟩

omit [IsAlgClosed F] [IsAlgClosed L] in
theorem essential_cardinal [Algebra.EssFiniteType F L] (h : ℵ₀ ≤ #F) : #L ≤ #F := by
  obtain ⟨s,hs⟩ := IntermediateField.fg_top_iff.mpr (inferInstance : Algebra.EssFiniteType F L)
  have hu := IntermediateField.cardinalMk_adjoin_le F (s : Set L)
  rw [hs] at hu
  exact (mk_le_of_injective (show Function.Injective (fun x : L => (⟨x,trivial⟩ : (⊤ : IntermediateField F L))) from
    fun _ _ e => congrArg Subtype.val e)).trans (hu.trans (max_le (max_le le_rfl (mk_le_aleph0.trans h)) h))

end SharpPeriods.CurveTest
