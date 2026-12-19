module

public import PeriodSchemes.Place
public import PeriodCech.Open

@[expose] public section

/-!
# The quotient of the affine charts is homeomorphic to the complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

namespace Frame

variable {X Y : Space} {m : ℕ} {C : Cover X m} (E : Frame C)
  {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (B : AffineRings.Affine K)
  (f : Y ⟶ X) [IsClosedImmersion f.left]

def render : (E.data p B f).Space → Point X :=
  Quotient.lift (fun x => E.place p B f x.1 x.2) (fun _ _ h => (E.same p B f _ _ _ _).mp h)

theorem bijective : Function.Bijective (E.render p B f) := by
  let G := E.data p B f
  constructor
  · intro z w h
    obtain ⟨i,x,rfl⟩ := G.covers z
    obtain ⟨j,y,rfl⟩ := G.covers w
    exact (G.point_eq _ _ _ _).mpr ((E.same p B f _ _ _ _).mpr h)
  intro x
  obtain ⟨i,hi⟩ := C.covers (origin x)
  have hx : x ∈ range (E.place p B f i) := by rw [E.image,Chart.image]; exact hi
  obtain ⟨z,hz⟩ := hx
  exact ⟨G.point i z,hz⟩

theorem continuous_render : Continuous (E.render p B f) :=
  continuous_def.mpr (fun _ h => ((E.data p B f).open_iff _).mpr
    (fun i => h.preimage (E.embedding p B f i).continuous))

theorem render_open : IsOpenMap (E.render p B f) := by
  let G := E.data p B f
  intro W hW
  have he : E.render p B f '' W = ⋃ i, E.place p B f i '' (G.point i ⁻¹' W) := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨i,y,rfl⟩ := G.covers z
      exact ⟨i,y,hz,rfl⟩
    rintro ⟨i,y,hy,rfl⟩
    exact ⟨G.point i y,hy,rfl⟩
  rw [he]
  exact isOpen_iUnion (fun i => (E.embedding p B f i).isOpenMap _ (hW.preimage (G.continuous_point i)))

/-- The quotient obtained by gluing the complex algebraic
charts is the usual space of complex points. -/
def homeo : (E.data p B f).Space ≃ₜ Point X :=
  (Equiv.ofBijective _ (E.bijective p B f)).toHomeomorphOfContinuousOpen
    (E.continuous_render p B f) (E.render_open p B f)

theorem projection (x : (E.data p B f).Space) :
    (E.data p B f).projection x = slot p B (E.homeo p B f x) := by
  obtain ⟨i,y,rfl⟩ := (E.data p B f).covers x
  exact E.base p B f _ _

theorem boundary (x : (E.data p B f).Space) :
    x ∈ (E.data p B f).part ↔ E.homeo p B f x ∈ range (along f) := by
  obtain ⟨i,y,rfl⟩ := (E.data p B f).covers x
  rw [Cech.Gluing.in_part]
  exact E.within p B f _ _

end Frame
end SharpPeriods.Schemes
