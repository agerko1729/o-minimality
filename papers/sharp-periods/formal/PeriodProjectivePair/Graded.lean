module

public import PeriodProjectivePair.ChartMaps
public import PeriodProj.Standard
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public section

/-!
# Graded morphisms and induced maps on localized homogeneous fractions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Pair

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory HomogeneousIdeal HomogeneousLocalization

namespace Map

variable {ι K R T : Type} [Field K] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
  {p : ι → R} {q : ι → T} (A : Map K p q)
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {ℬ : ℕ → Submodule K T} [GradedRing ℬ]
  (h : Proj.Standard K p 𝒜) (g : Proj.Standard K q ℬ)

def graded : 𝒜 →+*ᵍ ℬ where
  toRingHom := A.hom.toRingHom
  map_mem {i x} hx := by
    rw [← h] at hx
    rw [← g]
    obtain ⟨w,hw,rfl⟩ := hx
    exact ⟨w,hw,(A.homogeneous w).symm⟩

theorem relevant : irrelevant ℬ ≤ (irrelevant 𝒜).map (A.graded h g) := by
  apply (irrelevant_le _).mpr
  intro i hi x hx
  change x ∈ ℬ i at hx
  rw [← g] at hx
  obtain ⟨w,hw,rfl⟩ := hx
  have ht : aeval p w ∈ 𝒜 i := by rw [← h]; exact ⟨w,hw,rfl⟩
  have hz := mem_irrelevant_of_mem 𝒜 hi ht
  change aeval q w ∈ (irrelevant 𝒜).toIdeal.map A.hom.toRingHom
  rw [← A.homogeneous w]
  exact Ideal.mem_map_of_mem _ hz

def scheme : AlgebraicGeometry.Proj ℬ ⟶ AlgebraicGeometry.Proj 𝒜 :=
  AlgebraicGeometry.Proj.map (A.graded h g) (A.relevant h g)

variable {u : R} {v : T} (e : A.hom u = v)

def awayMap : HomogeneousLocalization.Away 𝒜 u →+* HomogeneousLocalization.Away ℬ v :=
  e ▸ HomogeneousLocalization.Away.map (A.graded h g) u

theorem fraction {d : ℕ} (hu : u ∈ 𝒜 d) (hv : v ∈ ℬ d) (k : ℕ) (x : R) (hx : x ∈ 𝒜 (k • d)) :
    A.awayMap h g e (HomogeneousLocalization.Away.mk 𝒜 hu k x hx) =
    HomogeneousLocalization.Away.mk ℬ hv k (A.hom x) ((A.graded h g).map_mem hx) := by
  subst v
  exact HomogeneousLocalization.Away.map_mk (A.graded h g) u hu k x hx

theorem map_away {d : ℕ} (hu : u ∈ 𝒜 d) (hv : v ∈ ℬ d) (hd : 0 < d) :
    AlgebraicGeometry.Proj.awayι ℬ _ hv hd ≫ A.scheme h g =
    Spec.map (CommRingCat.ofHom (A.awayMap h g e)) ≫ AlgebraicGeometry.Proj.awayι 𝒜 _ hu hd := by
  subst v
  exact AlgebraicGeometry.Proj.awayι_comp_map (A.graded h g) (A.relevant h g) hd _ hu

end Map

end SharpPeriods.SmoothProj.Pair
