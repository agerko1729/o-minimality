module

public import PeriodAffineSphere.AffineEmbedding
public import PeriodAffineSphere.Lift
public import PeriodSphere.Flat

@[expose] public section

/-!
# Finite Hardt trivializations of the entire affine scheme pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes CategoryTheory Boxes Stokes.Description
open scoped AffineRings

namespace Single

variable {R K : Type} [CommRing R] [Algebra ℂ R] [CommRing K] [Algebra ℂ K]
  (E : AffineRings.Affine R) (S : AffineRings.Affine K) (p : K →ₐ[ℂ] R) (I : Ideal R)

theorem locus_signs : Described (· ∈ (embedded E).incidence (bundle (specMap p) S (cut I)).locus) := by
  refine (S.fiber_described E p ⊥).of_iff (fun z => ?_)
  exact iff_of_eq (congrArg (suffix z ∈ ·) (embedded_fiber E S p I _).symm)

theorem cut_signs : Described (· ∈ (embedded E).incidence (bundle (specMap p) S (cut I)).boundary) := by
  refine ((E.described I).pull (Tuple.copy (Volumes.Copy.right S.dim E.dim))).of_iff (fun z => ?_)
  exact iff_of_eq (congrArg (suffix z ∈ ·) (embedded_cut E I).symm)

/-- Hardt trivializations of the entire affine scheme pair. -/
theorem models {U : Set S.Ambient} (hU : Described (· ∈ U)) :
    ∃ N, Triangulating.Models (embedded E) (bundle (specMap p) S (cut I)) U N := by
  obtain ⟨d,hd⟩ := locus_signs E S p I
  obtain ⟨b,hb⟩ := cut_signs E S p I
  obtain ⟨u,hu⟩ := hU
  let N := S.dim+E.dim+u+b+d
  refine ⟨N,Triangulating.models (by unfold N; omega) (hd.mono (by unfold N; omega)) (hb.mono (by unfold N; omega))
    (hu.mono (by unfold N; omega)) (fun _ _ => ?_)⟩
  exact (closed_embedding (cut I)).isClosed_range.preimage continuous_subtype_val

end Single

theorem subdivision {a n q : ℕ} (P : Sphere.System a n q) :
    ∃ N, Triangulating.Models (Single.embedded (frame P)) (family P) P.branch N :=
  Single.models (frame P) (baseFrame a) _ ⊤ P.branch_test
end SharpPeriods.AlgSphere
