module

public import PeriodSchemes.Chart
public import PeriodSchemes.Quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

/-!
# Smooth affine pieces of reduced closed subsets
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

variable {S : Schemes.Space}

theorem subchart {U : Set S.left} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ D : Schemes.Chart S, D.support.Nonempty ∧ D.support ⊆ U := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨_,⟨V,hV,rfl⟩,hxV,hVU⟩ := S.left.isBasis_affineOpens.exists_subset_of_mem_open hx ho
  change IsAffineOpen V at hV
  let D := Schemes.Chart.ofSpec _ hV.fromSpec
  have he : D.support = (V : Set S.left) := hV.range_fromSpec
  exact ⟨D,he.symm ▸ ⟨x,hxV⟩,he.symm ▸ hVU⟩

theorem smooth_chart [LocallyOfFiniteType S.hom] [AlgebraicGeometry.IsReduced S.left]
    {U : Set S.left} (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ D : Schemes.Chart S, D.support.Nonempty ∧ D.support ⊆ U ∧ Smooth (Schemes.affine D.ring).hom := by
  have hd := S.hom.dense_smoothLocus_of_perfectField
  obtain ⟨D,hn,hD⟩ := subchart (ho.inter S.hom.smoothLocus.isOpen) (hd.inter_open_nonempty U ho hn)
  refine ⟨D,hn,hD.trans inter_subset_left,?_⟩
  rw [← D.enter.w]
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ => (hD ⟨x,rfl⟩).2

variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem closed_cut (I : Ideal R) : IsClosedImmersion (Schemes.cut I).left :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

theorem cut_range {T : Set (PrimeSpectrum R)} (hT : IsClosed T) :
    range (Schemes.cut (PrimeSpectrum.vanishingIdeal T)).left = T := by
  change range (PrimeSpectrum.comap (Ideal.Quotient.mk (PrimeSpectrum.vanishingIdeal T))) = T
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker,
    PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,hT.closure_eq]

theorem cut_reduced (T : Set (PrimeSpectrum R)) :
    AlgebraicGeometry.IsReduced (Schemes.affine (R ⧸ PrimeSpectrum.vanishingIdeal T)).left := by
  let _ := (Ideal.isRadical_iff_quotient_reduced _).mp (PrimeSpectrum.isRadical_vanishingIdeal T)
  exact inferInstanceAs (AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (R ⧸ PrimeSpectrum.vanishingIdeal T))))

end SharpPeriods.RelativeBetti.Geometric
