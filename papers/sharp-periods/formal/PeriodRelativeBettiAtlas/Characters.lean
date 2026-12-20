module

public import PeriodRelativeBettiAtlas.Rings

@[expose] public section

/-!
# The intrinsic comparison on fibers of the affine character rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes Hypercover
open scoped Schemes AffineRings

namespace Layout

variable {K : Type} [CommRing K] [Algebra ℂ K] {N : ℕ} {X Y : Space} {i : Y ⟶ X}
  {C : Hypercover.Pair i N N} {p : X ⟶ affine K} (A : Layout C p) (j l : (shape N).Node)

def convert : Character (A.R j) ≃ₜ Point ((ladder C.map).term j) :=
  (affineHomeo _).trans (pointHomeo (A.iso j))

theorem maps_point (e : (shape N).Edge j l) (x : Character (A.R l)) :
    A.convert j (A.rings.pointMap j l e x) = along ((ladder C.map).arrow j l e) (A.convert l x) := by
  change specMap (x.comp (A.pull ((ladder C.map).arrow j l e))) ≫ (A.iso j).hom =
    (specMap x ≫ (A.iso l).hom) ≫ _
  rw [spec_comp,A.pull_spec]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem projects (x : Character (A.R j)) :
    along (Base.parameter C p j) (A.convert j x) = specMap (A.rings.projection j x) := by
  change (specMap x ≫ (A.iso j).hom) ≫ _ = specMap (x.comp (A.param j))
  rw [Category.assoc,spec_comp,param,spec_recover]

def frame : Frame C p (specMap : Character K → Point (affine K)) A.rings.bundle where
  chart j := A.convert j
  embedding j := (A.convert j).isEmbedding
  locus j t x := by
    change A.rings.projection j x = t ↔ _
    rw [A.projects j x,spec_inj.eq_iff]
  covers j _ x _ := (A.convert j).surjective x
  law j l e _ x := A.maps_point j l e x.1

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  [Algebra.FiniteType ℂ K] {k : ℕ} (hk : k+2 ≤ N) (x : Character K)

local instance baseFinite : LocallyOfFiniteType (affine K).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

def classes : (A.rings.bundle.fiber x).H k ≃ betti p i (specMap x) k :=
  A.frame.classes x hk

def linear : (A.rings.bundle.fiber x).Betti k ≃ₗ[ℂ] betti p i (specMap x) k :=
  A.frame.linear x hk

theorem linear_apply (z : (A.rings.bundle.fiber x).H k) :
    A.linear hk x ((A.rings.bundle.fiber x).identify k z) = A.classes hk x z :=
  A.frame.linear_apply x hk z

end Layout

end SharpPeriods.Hyperdescent.Pair
