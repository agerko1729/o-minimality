module

public import PeriodAffineSphere.Comparison
public import PeriodEmbeddings.Intrinsic

@[expose] public section

/-!
# Ordinary integration in a single smooth affine ambient space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open scoped AffineRings
open Schemes CategoryTheory

namespace Single

variable {R : Type} [CommRing R] [Algebra ℂ R] {I : Ideal R}
  (A : Regions (fullCover R) (cut I))
  (K : Type) [CommRing K] [Algebra ℂ K] [Algebra K R] [IsScalarTower ℂ K R]

variable (S : AffineRings.Affine K) (E : AffineRings.Affine R)

def model := Embeddings.layout (diagram I K) S (fun _ => E)

def actual := Embeddings.layout (A.covering (projection K)) S (fun i => AffineRings.affine (A i).ring)

def atlas : (diagram I K).Atlas (model (I := I) K S E)
    (family (projection K) S (cut I) (fullCover R) univ) :=
  ((arrow A K).identical (closed_arrow A K)).atlas (A.atlas _ (actual A K S) univ) (fun _ => E)

theorem atlas_at (i : Cech.Index 1) (x : (diagram I K).points i) :
    (atlas A K S E).chart i x = specMap x.val := by
  let f := (arrow A K).identical (closed_arrow A K)
  let t := (f.equiv i).symm x
  exact (compatible A K i t).symm.trans (congrArg (fun y : (diagram I K).points i => specMap y.val) (f.backward i x))

theorem realization [Nontrivial K] {k : ℕ} (z : (diagram I K).cochains.Cohomology k) :
    (A.atlas (projection K) (actual A K S) univ).pairing ((arrow A K).induced k z) = (atlas A K S E).pairing z :=
  (arrow A K).same (R := fun _ => E) (Q := (actual A K S).space) _ _
    (fun i x => (atlas_at A K S E i _).trans (compatible A K i x)) z

end Single
end SharpPeriods.AlgSphere
