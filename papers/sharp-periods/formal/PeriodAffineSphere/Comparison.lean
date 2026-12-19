module

public import PeriodAffineSphere.ClosedMap
public import PeriodEmbeddings.LiftAtlas

@[expose] public section

/-!
# Comparison with the canonical diagram of the scheme pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes CategoryTheory

namespace Single

variable {R : Type} [CommRing R] [Algebra ℂ R] {I : Ideal R}
  (A : Regions (fullCover R) (cut I))
  (K : Type) [CommRing K] [Algebra ℂ K] [Algebra K R] [IsScalarTower ℂ K R]

abbrev projection : affine R ⟶ affine K := toBase K

def arrow : Embeddings.Hom (diagram I K) (A.covering (projection K)) where
  map i := {
    toRingHom := (read A i).toRingHom
    commutes' b := by
      have he : (read A i).comp (IsScalarTower.toAlgHom ℂ K R) = A.base (projection K) i := by
        apply spec_inj
        rw [read,spec_comp,spec_recover,Regions.base,spec_recover]
        rfl
      exact DFunLike.congr_fun he b }
  comm i j h := by
    have he : (A.restriction i j h).comp (read A i) = read A j := by
      apply spec_inj
      rw [read,read,Regions.restriction,spec_comp,spec_recover,spec_recover,spec_recover,A.arrow_fac]
    exact AlgHom.ext (fun b => DFunLike.congr_fun he b)
  along i := preserve A i

theorem closed_arrow : (arrow A K).Closed := fun i => closed A i

theorem compatible (i : Cech.Index 1) (x : (A.covering (projection K)).points i) :
    specMap ((arrow A K).point i x).val = A.chart (projection K) i x := by
  let b : Character (A i).ring := x.val
  change specMap (b.comp (read A i)) = applyAt (A i).into b
  rw [spec_comp,read,spec_recover]
  rfl

end Single
end SharpPeriods.AlgSphere
