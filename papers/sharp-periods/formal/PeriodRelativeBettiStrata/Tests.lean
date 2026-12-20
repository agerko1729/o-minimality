module

public import PeriodSchemes.Image
public import Mathlib.RingTheory.Spectrum.Prime.ConstructibleSet

@[expose] public section

/-!
# Finite algebraic tests on complex points of an affine base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Strata

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Topology
open scoped Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]

abbrev Pt (R : Type) [CommRing R] [Algebra ℂ R] := R →ₐ[ℂ] ℂ

def Same (T : Finset R) (x y : Pt R) := ∀ r ∈ T, x r = 0 ↔ y r = 0

theorem Same.mono {S T : Finset R} {x y : Pt R} (h : Same T x y) (g : S ⊆ T) : Same S x y :=
  fun _ hr => h _ (g hr)

theorem Same.symm {T : Finset R} {x y : Pt R} (h : Same T x y) : Same T y x :=
  fun _ hr => (h _ hr).symm

def Decides {α : Sort*} (f : Pt R → α) := ∃ T : Finset R, ∀ x y, Same T x y → f x = f y

theorem Decides.join {ι : Type} {α : ι → Sort*} (I : Finset ι) (f : ∀ i, Pt R → α i)
    (h : ∀ i ∈ I, Decides (f i)) :
    ∃ T : Finset R, ∀ x y, Same T x y → ∀ i ∈ I, f i x = f i y := by
  choose S hS using fun i : ↥I => h i.val i.2
  refine ⟨I.attach.biUnion S,fun x y he i hi => hS ⟨i,hi⟩ x y (he.mono ?_)⟩
  exact fun _ hr => Finset.mem_biUnion.mpr ⟨⟨i,hi⟩,Finset.mem_attach _ _,hr⟩

theorem Decides.both {α β : Sort*} {f : Pt R → α} {g : Pt R → β} (hf : Decides f) (hg : Decides g) :
    ∃ T : Finset R, ∀ x y, Same T x y → f x = f y ∧ g x = g y := by
  obtain ⟨T,hT⟩ := hf
  obtain ⟨U,hU⟩ := hg
  exact ⟨T ∪ U,fun x y h => ⟨hT x y (h.mono Finset.subset_union_left),hU x y (h.mono Finset.subset_union_right)⟩⟩

def origin (x : Pt R) : PrimeSpectrum R := Schemes.origin (Schemes.specMap x)

theorem origin_test (x : Pt R) (a : R) : a ∈ (origin x).asIdeal ↔ x a = 0 := by
  change x a ∈ IsLocalRing.maximalIdeal ℂ ↔ _
  simp

theorem constructible {S : Set (PrimeSpectrum R)} (h : IsConstructible S) :
    Decides (fun x : Pt R => origin x ∈ S) := by
  obtain ⟨T,rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr h
  let F (a : PrimeSpectrum.BasicConstructibleSetData R) := insert a.f (Finset.univ.image a.g)
  refine ⟨T.biUnion F,fun x y h => propext ?_⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet,mem_iUnion]
  refine exists_congr fun a => exists_congr fun ha => ?_
  have hv := h.mono (show F a ⊆ T.biUnion F from fun _ hr => Finset.mem_biUnion.mpr ⟨a,ha,hr⟩)
  simp only [PrimeSpectrum.BasicConstructibleSetData.toSet,mem_sdiff,PrimeSpectrum.mem_zeroLocus,
    range_subset_iff,singleton_subset_iff,SetLike.mem_coe,origin_test]
  exact and_congr (forall_congr' fun j => hv _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem _ (Finset.mem_univ j)))) (not_congr (hv _ (Finset.mem_insert_self _ _)))

end SharpPeriods.RelativeBetti.Strata
