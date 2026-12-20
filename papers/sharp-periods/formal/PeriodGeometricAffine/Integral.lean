module

public import PeriodGeometricAffine.Component
public import PeriodGeometricComparison.Domain

@[expose] public section

/-!
# Integral coframed charts around every point of a smooth base
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricAffine


open AlgebraicBundle
open scoped Schemes AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] (M : S.left.Modules)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem component {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [_root_.IsReduced A] {n : ℕ} (C : Coframe.Coordinates ℂ A (Fin n)) (x : PrimeSpectrum A) :
    ∃ (U Z : Set (PrimeSpectrum A)), IsOpen U ∧ x ∈ U ∧ U ⊆ Z ∧ IsIrreducible Z := by
  obtain ⟨P,hP,hx⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ x.asIdeal)
  obtain ⟨t,ht,hh⟩ := projector P hP C
  let g : PrimeSpectrum A := ⟨P,hP.1.1⟩
  refine ⟨PrimeSpectrum.basicOpen t,closure {g},(PrimeSpectrum.basicOpen t).isOpen,?_,?_,
    isIrreducible_singleton.closure⟩
  · apply (PrimeSpectrum.mem_basicOpen t x).mpr
    intro he
    have hu := x.asIdeal.add_mem (hx ht) he
    rw [sub_add_cancel] at hu
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem hu isUnit_one)
  · intro y hy
    rw [PrimeSpectrum.closure_singleton]
    change P ≤ y.asIdeal
    intro a ha
    exact (y.isPrime.mem_or_mem (show a*t ∈ y.asIdeal by rw [hh a ha]; exact y.asIdeal.zero_mem)).resolve_right
      ((PrimeSpectrum.mem_basicOpen t y).mp hy)

theorem integral_chart (x : S.left) : ∃ D : Chart M, x ∈ D.U.val ∧ IsDomain D.ring := by
  obtain ⟨C,hx,_⟩ := shrink M ⊤ x trivial
  let j := (Op.chart C.U).enter
  have hj : range j.left = (C.U.val : Set S.left) := C.U.property.range_fromSpec
  obtain ⟨v,rfl⟩ := hj.superset hx
  have : _root_.IsReduced C.ring := RationalSections.reduced (t := C.t) C.etale
  obtain ⟨U,Z,ho,hu,huz,hz⟩ := component (AffineArithmetic.coframe C.coordinates) v
  let W := j.left '' U
  have hw : IsOpen W := j.left.isOpenEmbedding.isOpenMap _ ho
  obtain ⟨D,hy,hD⟩ := shrink M ⟨W,hw⟩ (j.left v) ⟨v,hu,rfl⟩
  let l := (Op.chart D.U).enter
  have hl : range l.left = (D.U.val : Set S.left) := D.U.property.range_fromSpec
  have ht : (D.U.val : Set S.left) ⊆ j.left '' Z := (show (D.U.val : Set S.left) ⊆ W from hD).trans
    (image_mono huz)
  have e := (hz.image j.left j.left.continuous.continuousOn).preimage l.left.isOpenEmbedding
    ⟨j.left v,ht hy,hl.superset hy⟩
  have he : l.left ⁻¹' (j.left '' Z) = univ :=
    eq_univ_of_forall fun z => ht (hl.subset ⟨z,rfl⟩)
  exact ⟨D,hy,GeometricComparison.domain D ((congrArg IsIrreducible he).mp e)⟩

end SharpPeriods.GeometricAffine
