module

public import PeriodGeometricAffine.Extend
public import PeriodGeometricComparison.Chart
public import PeriodGeometricDirect.Equation

@[expose] public section

/-!
# A regular comparison on any integral coframed chart of a Betti stratum
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricAffine

open GeometricPeriods FreeConnection AlgebraicBundle
open scoped Schemes AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
  {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [IsDomain A]
    (j : space A ⟶ S) {n : ℕ} (C : Coframe.Coordinates ℂ A (Fin n))

open RelativeBetti.Geometric GeometricDirect

omit [Algebra.Smooth ℂ A] in
theorem generic : ∃ d : A, d ≠ 0 ∧ ∀ a : A,
    Supports P.p P.i (range (Schemes.principal (a*d) ≫ j).left) := by
  let z : (space A).left := (⟨⊥,inferInstance⟩ : PrimeSpectrum A)
  obtain ⟨V,hV,⟨_,hv,y,rfl⟩,h⟩ := selectable P.p P.i (range j.left) ⟨_,mem_range_self z⟩
  let W : Set (PrimeSpectrum A) := j.left ⁻¹' V
  have ho : IsOpen W := hV.preimage j.left.continuous
  obtain ⟨_,⟨d,rfl⟩,hd,hW⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show y ∈ W from hv) ho
  have he : d ≠ 0 := fun e => (PrimeSpectrum.mem_basicOpen d y).1 hd (e ▸ y.asIdeal.zero_mem)
  refine ⟨d,he,fun a => h _ ?_⟩
  rintro _ ⟨b,rfl⟩
  have hy : (Schemes.principal (a*d)).left b ∈ PrimeSpectrum.basicOpen (a*d) :=
    (Schemes.principal_range (a*d)).subset (mem_range_self b)
  rw [PrimeSpectrum.basicOpen_mul] at hy
  exact ⟨hW hy.2,mem_range_self ((Schemes.principal (a*d)).left b)⟩

include C in
theorem realize : Realizes P j := by
  obtain ⟨a,ha,hh⟩ := GeometricDirect.chart P.p P.i P.degree j
  obtain ⟨d,hd,h⟩ := generic P j
  let q := a*d
  have hq : q ≠ 0 := mul_ne_zero ha hd
  obtain ⟨hs,hb⟩ := hh q (dvd_mul_right a d)
  have := hs
  have : IsDomain (Schemes.Away q) := IsLocalization.Away.isDomain _ hq
  have : Algebra.FormallyEtale A (Schemes.Away q) := Algebra.FormallyEtale.of_isLocalization (Submonoid.powers q)
  obtain ⟨T⟩ := hb P.degree le_rfl
  let u := Schemes.principal q ≫ j
  let D := GeometricComparison.image P u (h a) T gaussManin
  let e := ApparentPeriods.compatible u (GeometricComparison.compatible P u (h a)) D
  exact extend P j C q T.deRham.D (AlgebraicBundleRealization.connection T.deRham) hq e
    (GeometricComparison.arithmetic P u (h a) T gaussManin)

end SharpPeriods.GeometricAffine
