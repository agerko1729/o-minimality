module

public import PeriodSpecializationStrata.Patch

@[expose] public section

/-!
# A finite partition simultaneously valid over all field extensions
-/

namespace SharpPeriods.SpecializationStrata

open Function

set_option autoImplicit false

noncomputable section

/-!
## Composition and refinement of smooth principal charts
-/

section Refine

open SpecializationEtale SpecializationBoundary

variable {A : Type} [CommRing A] {I : Ideal A} (f : A)
  (B : Type) [CommRing B] [Algebra (A ⧸ I) B]
  [IsLocalization.Away (Ideal.Quotient.mk I f) B] (y : B)

theorem shrink (h : y ≠ 0) : ∃ g ∉ I, IsLocalization.Away (Ideal.Quotient.mk I (f*g)) (Open y) := by
  obtain ⟨z,hz,hl⟩ := multiply B (Open y) (Ideal.Quotient.mk I f) y h
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨g,mt Ideal.Quotient.eq_zero_iff_mem.mpr hz,by rwa [map_mul]⟩

variable (A) [Algebra ℂ A]

/-- Properties of the map from A to a smooth affine patch. -/
abbrev Rule := ∀ {B : Type} [CommRing B] [Algebra ℂ B], (A →ₐ[ℂ] B) → Prop

variable {A} (C : Rule A)

def Generic : Prop := ∀ W : Piece A, ∃ a : W.B, a ≠ 0 ∧ C ((into a).comp W.map)

theorem Piece.refine (W : Piece A) (h : Generic C) :
    ∃ g ∉ W.ideal, ∃ V : Piece A, V.ideal = W.ideal ∧ V.denom = W.denom*g ∧ C V.map := by
  obtain ⟨a,ha,hc⟩ := h W
  obtain ⟨g,hg,hl⟩ := shrink (I := W.ideal) W.denom W.B a ha
  have : IsScalarTower ℂ (A ⧸ W.ideal) (Open a) := inferInstance
  have : Algebra.Etale W.B (Open a) := Algebra.Etale.of_isLocalizationAway a
  have : Algebra.Smooth ℂ (Open a) := Algebra.Smooth.comp ℂ W.B _
  let V : Piece A := {
    ideal := W.ideal, denom := W.denom*g, nz := W.prime.mul_notMem W.nz hg,
    B := Open a, dimension := W.dimension, frame := W.frame.extend (Open a) }
  have he : V.map = (into a).comp W.map := by
    apply AlgHom.ext
    intro x
    exact IsScalarTower.algebraMap_apply (A ⧸ W.ideal) W.B (Open a) _
  exact ⟨g,hg,V,rfl,rfl,he.symm ▸ hc⟩

end Refine

/-!
## Framed smooth opens in irreducible finite type schemes
-/

section Start

open SpecializationEtale SpecializationBoundary

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (I : Ideal A) [I.IsPrime]
  (f : A) (hf : f ∉ I)
include hf

theorem start : ∃ g ∉ I, ∃ W : Piece A, W.ideal = I ∧ W.denom = f*g := by
  let x := Ideal.Quotient.mk I f
  have hx : x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hf
  have : IsDomain (Open x) := IsLocalization.Away.isDomain (Open x) hx
  have : Algebra.FiniteType ℂ (Open x) := Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ (A ⧸ I)) inferInstance
  obtain ⟨y,hy,hB⟩ := generic_smooth (Open x)
  obtain ⟨n,⟨F⟩⟩ := standard (Open y)
  obtain ⟨g,hg,he⟩ := shrink (I := I) f (Open x) y hy
  let W : Piece A := {
    ideal := I, denom := f*g, nz := (show I.IsPrime from inferInstance).mul_notMem hf hg,
    B := Open y, dimension := n, frame := F }
  exact ⟨g,hg,W,rfl,rfl⟩

theorem patch {C : Rule A} (h : Generic C) :
    ∃ g ∉ I, ∃ W : {W : Piece A // C W.map}, W.val.set = region I (f*g) := by
  obtain ⟨g,hg,W,h₁,h₂⟩ := start I f hf
  obtain ⟨a,ha,V,h₃,h₄,hc⟩ := W.refine C h
  rw [h₁] at ha
  refine ⟨g*a,(show I.IsPrime from inferInstance).mul_notMem hg ha,⟨V,hc⟩,?_⟩
  simp only [Piece.set,h₃,h₄,h₁,h₂,mul_assoc]

end Start

/-!
## A finite partition simultaneously valid over all field extensions
-/

section PartitionRule

variable {A : Type} [CommRing A] [Algebra ℂ A] (C : Rule A) (S : Set (PrimeSpectrum A))

/-- A family of disjoint smooth affine patches satisfying a given rule. -/
structure Family where
  size : ℕ
  patch : Fin size → Piece A
  property : ∀ i, C (patch i).map
  inside : ∀ i, (patch i).set ⊆ S
  cover : ∀ x ∈ S, ∃! i, x ∈ (patch i).set

variable {C S} (F : Family C S)

theorem Family.points {L : Type} [Field L] [Algebra ℂ L] (f : A →ₐ[ℂ] L) (h : point f ∈ S) :
    ∃! i : Fin F.size, ∃! j : (F.patch i).B →ₐ[ℂ] L, j.comp (F.patch i).map = f := by
  simp_rw [← Piece.factors]
  exact F.cover _ h

theorem family (h : Partitions (fun W : {W : Piece A // C W.map} => W.val.set) S) :
    Nonempty (Family C S) := by
  classical
  obtain ⟨T,ht,he⟩ := h
  let e := Fintype.equivFin T
  refine ⟨⟨_,fun i => (e.symm i).val.val,fun i => (e.symm i).val.property,
    fun i => ht _ (e.symm i).property,fun x hx => ?_⟩⟩
  obtain ⟨W,⟨hw,hs⟩,hu⟩ := he x hx
  exact ⟨e ⟨W,hw⟩,by simpa only [Equiv.symm_apply_apply] using hs,fun i hi =>
    (e.symm_apply_eq).mp (Subtype.ext (hu _ ⟨(e.symm i).property,hi⟩))⟩

theorem families [Algebra.FiniteType ℂ A] (h : Generic C) (I : Ideal A) (f : A) :
    Nonempty (Family C (region I f)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  exact family (partition _ (fun J _ t ht => patch J t ht h) I f)

theorem strata [Algebra.FiniteType ℂ A] (h : Generic C) : Nonempty (Family C Set.univ) := by
  rw [← everywhere]
  exact families h ⊥ 1

end PartitionRule

end
end SharpPeriods.SpecializationStrata
