module

public import PeriodAffineSphere.Lift
public import PeriodSphere.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

/-!
# Smoothness of the scheme morphism and absolute transport on products
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Sphere CategoryTheory Cycles.Transport
open scoped Schemes

theorem empty (R : Type) [CommRing R] [Algebra ℂ R] :
    range (Schemes.along (Schemes.cut (⊤ : Ideal R))) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨x,_⟩
  let f := Schemes.algebraMapOf x
  have he : (1 : R ⧸ (⊤ : Ideal R)) = 0 := by
    rw [← map_one (Ideal.Quotient.mk (⊤ : Ideal R))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr Submodule.mem_top
  have h := congrArg f he
  rw [map_one,map_zero] at h
  exact one_ne_zero h

variable {a n q : ℕ} (P : System a n q)

theorem absolute (s : Sphere.Space a) : (family P).boundary s = ∅ := empty _

theorem travels_iff {W : Set (Sphere.Space a)} (T : Product (family P) W)
    {s t : Sphere.Space a} (γ : Path s t) (hγ : ∀ i, γ i ∈ W) (hP : ∀ i, γ i ∈ P.branch)
    (hs : s ∈ P.branch) (ht : t ∈ P.branch) (c : (singular n).obj ((family P).fiber t)) :
    (family P).Travels γ (singular n) (cycle P ⟨s,hs⟩) c ↔ c = cycle P ⟨t,ht⟩ := by
  have h := travel P γ hP hs ht
  have hs' : s ∈ W := by simpa using hγ 0
  have ht' : t ∈ W := by simpa using hγ 1
  exact ⟨fun hc => (T.endpoint γ hγ hs' ht' hc).trans (T.endpoint γ hγ hs' ht' h).symm,fun he => he.symm ▸ h⟩

open CategoryTheory AlgebraicGeometry

theorem Single.smooth_projection (K R : Type) [CommRing K] [CommRing R] [Algebra ℂ K] [Algebra ℂ R]
    [Algebra K R] [IsScalarTower ℂ K R] (h : Algebra.Smooth K R) :
    AlgebraicGeometry.Smooth (Single.projection (R := R) K).left :=
  (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth) (φ := CommRingCat.ofHom (algebraMap K R))).mpr
    (RingHom.smooth_algebraMap.mpr h)

theorem smooth_family : AlgebraicGeometry.Smooth (proj P).left :=
  Single.smooth_projection _ _ P.smooth
end SharpPeriods.AlgSphere
