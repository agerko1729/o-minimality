module

public import PeriodGeometricDirect.Basis
public import PeriodArithmeticPullback
public import PeriodRationalSections

@[expose] public section

/-!
# Finding integral affine open charts inside every nonempty open of a smooth scheme
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open AlgebraicBundle RelativeBetti.Geometric TopologicalSpace
open scoped Schemes
variable {S : Schemes.Space} {M : S.left.Modules}

theorem domain (D : Chart M) (h : IsIrreducible (univ : Set (PrimeSpectrum D.ring))) :
    IsDomain D.ring := by
  have : _root_.IsReduced D.ring := RationalSections.reduced (t := D.t) D.etale
  have e := PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp h
  rw [PrimeSpectrum.vanishingIdeal_univ,nilradical_eq_zero] at e
  have : NoZeroDivisors D.ring := ⟨fun hz => e.mem_or_mem hz⟩
  exact NoZeroDivisors.to_isDomain _

variable (M) [Smooth S.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem open_chart {O : Set S.left} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ D : Chart M, IsDomain D.ring ∧ (D.U.val : Set S.left) ⊆ O := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨C,hxC,hC⟩ := shrink M ⟨O,ho⟩ x hx
  let A := Schemes.affine C.ring
  let j : A ⟶ S := (Op.chart C.U).enter
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion (Op.chart C.U).enter.left)
  have hj : range j.left = (C.U.val : Set S.left) := C.U.property.range_fromSpec
  obtain ⟨a,_⟩ := hj.superset hxC
  have : LocallyOfFiniteType A.hom := Hyperdescent.Pair.Layout.baseFinite
  have : NoetherianSpace A.left := noetherian A
  have ht : (⊤ : Closeds A.left) ≠ ⊥ := by
    intro h
    have : a ∈ (⊥ : Closeds A.left) := h ▸ mem_univ a
    exact this
  obtain ⟨L,V,hL,hV,he⟩ := Strata.component ⊤ ht
  have hVL : (V : Set A.left)ᶜ ⊆ L := fun z hz =>
    (show z ∈ L ∨ z ∈ V from show z ∈ L ⊔ V from he.symm ▸ mem_univ z).resolve_right hz
  obtain ⟨v,_,hv⟩ := Set.sdiff_nonempty.mpr hV.not_ge
  let W := j.left '' (V : Set A.left)ᶜ
  have hw : IsOpen W := j.left.isOpenEmbedding.isOpenMap _ V.isClosed.isOpen_compl
  obtain ⟨D,hy,hD⟩ := shrink M ⟨W,hw⟩ (j.left v) ⟨v,hv,rfl⟩
  let l := (Op.chart D.U).enter
  have hl : range l.left = (D.U.val : Set S.left) := D.U.property.range_fromSpec
  have hD' : (D.U.val : Set S.left) ⊆ j.left '' (L : Set A.left) := (show (D.U.val : Set S.left) ⊆ W from hD).trans
    (image_mono hVL)
  have e := (hL.image j.left j.left.continuous.continuousOn).preimage l.left.isOpenEmbedding
    ⟨j.left v,hD' hy,hl.superset hy⟩
  rw [show l.left ⁻¹' (j.left '' (L : Set A.left)) = univ from
    eq_univ_of_forall fun z => hD' (hl.subset ⟨z,rfl⟩)] at e
  exact ⟨D,domain D e,(hD'.trans (image_subset_range _ _)).trans (hj.subset.trans hC)⟩

end SharpPeriods.GeometricComparison
