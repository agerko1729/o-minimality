module

public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import PeriodBoundaryStrata.Theorem

@[expose] public section

/-!
# Field isomorphisms fixing finitely many prescribed scalars
-/

namespace SharpPeriods.BoundaryLefschetz

open Set Function Cardinal

set_option autoImplicit false

noncomputable section

/-!
## Size of algebraically closed geometric generic fields
-/

section d46card

theorem size (R S:Type)[CommRing R][CommRing S][Algebra R S][h:Algebra.FiniteType R S]:
    #S ≤ max #R ℵ₀:=by
  obtain ⟨n,f,hf⟩:=Algebra.FiniteType.iff_quotient_mvPolynomial''.mp h
  refine (mk_le_of_surjective hf).trans (MvPolynomial.cardinalMk_le_max.trans ?_)
  exact max_le (max_le (le_max_left ..) (mk_le_aleph0.trans (le_max_right ..))) (le_max_right ..)

theorem large : ℵ₀ < #ℂ:=(aleph0_lt_mk (α:=ℝ)).trans_le (mk_le_of_injective Complex.ofReal_injective)

theorem field (C:Type)[CommRing C][Algebra ℂ C][IsDomain C][Algebra.FiniteType ℂ C]:
    #(BoundaryGeneric.FieldOf C)=#ℂ:=by
  have:=BoundaryFinite.field_alg C
  have hc:ℵ₀ ≤ #ℂ:=large.le
  have a:=Algebra.IsAlgebraic.cardinalMk_le_max C (FractionRing C)
  have b:=Algebra.IsAlgebraic.cardinalMk_le_max (FractionRing C) (BoundaryGeneric.FieldOf C)
  refine le_antisymm ?_ (mk_le_of_injective (algebraMap ℂ (BoundaryGeneric.FieldOf C)).injective)
  exact b.trans (max_le (a.trans (max_le ((size ℂ C).trans (max_le le_rfl hc)) hc)) hc)

end d46card

/-!
## Field isomorphisms fixing finitely many prescribed scalars
-/

section d46iso

open scoped Classical
variable (E:Type)[Field E][Algebra ℂ E][IsAlgClosed E]

theorem scalars (h:#E = #ℂ) (s:Finset ℂ):∃f:ℂ≃+*E,∀c∈s,f c=algebraMap ℂ E c:=by
  let R:=Algebra.adjoin ℚ (s:Set ℂ)
  have :Algebra.FiniteType ℚ R:=R.fg_iff_finiteType.mp ⟨s,rfl⟩
  have :FaithfulSMul R E:=(faithfulSMul_iff_algebraMap_injective R E).mpr
    ((algebraMap ℂ E).injective.comp Subtype.val_injective)
  have hc:#R≤ℵ₀:=(size ℚ R).trans (max_le mk_le_aleph0 le_rfl)
  have hi:ℵ₀ < #ℂ:=large
  obtain ⟨v,hv⟩:=exists_isTranscendenceBasis R ℂ
  obtain ⟨w,hw⟩:=exists_isTranscendenceBasis R E
  have cv:=IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hv hc hi
  have cw:=IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hw hc (h.symm ▸ hi)
  obtain ⟨e⟩:=Cardinal.eq.mp (cv.symm.trans (h.symm.trans cw))
  let V:=Algebra.adjoin R (range (Subtype.val:v→ℂ))
  let W:=Algebra.adjoin R (range (Subtype.val:w→E))
  have :IsAlgClosure V ℂ:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ hv
  have :IsAlgClosure W E:=IsAlgClosed.isAlgClosure_of_transcendence_basis _ hw
  let a:V≃ₐ[R]W:=hv.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans hw.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ E a.toRingEquiv,fun c ht=>?_⟩
  let q:R:=⟨c,Algebra.subset_adjoin ht⟩
  change _ = algebraMap W E (algebraMap R W q)
  rw [←a.commutes q]
  exact IsAlgClosure.equivOfEquiv_algebraMap ℂ E a.toRingEquiv (algebraMap R V q)

end d46iso

end
end SharpPeriods.BoundaryLefschetz
