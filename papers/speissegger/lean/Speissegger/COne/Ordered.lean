module

public import Speissegger.COne.Pullback
public import Speissegger.COne.Exact
public import Speissegger.COne.SphereLocalized

@[expose] public section

/-!
# Ordered transitions on the original open phase domains

The equivalences below identify the zero-extension
graphs with ordinary positive-duration trajectories of
the given field, including both endpoints in its domain.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Assembly DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

section Endpoints

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] [Zero F]
  {U D : Set E} {V : E → F} {x : E}

structure RegularEndpoint (U D : Set E) (V : E → F) (x : E) : Prop where
  inside : x ∈ D
  nearby : D ∈ 𝓝[U] x
  cont : ContinuousWithinAt V (U ∩ D) x
  nonzero : V x ≠ 0

theorem RegularEndpoint.continuous (h : RegularEndpoint U D V x) :
    ContinuousWithinAt (D.indicator V) U x := by
  have hv := h.cont
  rw [ContinuousWithinAt,nhdsWithin_inter_of_mem' h.nearby] at hv
  exact (show ContinuousWithinAt V U x from hv).congr_of_eventuallyEq
    (eventually_of_mem h.nearby fun _ hz => indicator_of_mem hz V) (indicator_of_mem h.inside V)

theorem RegularEndpoint.regular (h : RegularEndpoint U D V x) : D.indicator V x ≠ 0 := by
  rw [indicator_of_mem h.inside V]
  exact h.nonzero

end Endpoints

namespace Planar

open DulacOmin.Returns Speissegger.Itinerary

variable {A : Type} {V : A × Plane → Plane} {D S : Set (A × Plane)}
  {a : A} {x y z : Plane} {E F : Set (A × Ends)} {bs cs : List (Block A)} {γ : ℝ → Plane}

theorem segment_inside {T : ℝ} :
    Segment (fun p => D.indicator V (a,p)) univ γ 0 T ↔
    (a,γ 0) ∈ D ∧ (a,γ T) ∈ D ∧ Segment (fun p => V (a,p)) (sliceAt D a) γ 0 T := by
  have h := on_domain (V := V) (a := a) (D := D) (H := univ) (γ := γ) (t := T)
  rw [univ_inter] at h
  exact h

theorem graph_inside :
    (a,x,y) ∈ graph (D.indicator V) E bs ↔ (a,x,y) ∈ E ∧ (a,x) ∈ D ∧ (a,y) ∈ D ∧
      ∃ T γ, Segment (fun p => V (a,p)) (sliceAt D a) γ 0 T ∧ γ 0 = x ∧ γ T = y ∧ Tracks a γ bs 0 T := by
  constructor
  · rintro ⟨he,T,γ,h,rfl,rfl,ht⟩
    obtain ⟨h₀,h₁,h⟩ := segment_inside.mp h
    exact ⟨he,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  rintro ⟨he,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  exact ⟨he,T,γ,segment_inside.mpr ⟨h₀,h₁,h⟩,rfl,rfl,ht⟩

theorem first_inside :
    (a,x,y) ∈ firstGraph (D.indicator V) E bs S ↔ (a,x,y) ∈ E ∧ (a,y) ∈ S ∧
      (a,x) ∈ D ∧ (a,y) ∈ D ∧ ∃ T γ, Segment (fun p => V (a,p)) (sliceAt D a) γ 0 T ∧
        γ 0 = x ∧ γ T = y ∧ Tracks a γ bs 0 T ∧ ∀ q ∈ Ioo 0 T, (a,γ q) ∉ S := by
  constructor
  · rintro ⟨he,hs,T,γ,h,rfl,rfl,ht⟩
    obtain ⟨h₀,h₁,h⟩ := segment_inside.mp h
    exact ⟨he,hs,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  rintro ⟨he,hs,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  exact ⟨he,hs,T,γ,segment_inside.mpr ⟨h₀,h₁,h⟩,rfl,rfl,ht⟩

theorem first_unique (hr : RegularDomain D V)
    (h : (a,x,y) ∈ firstGraph (D.indicator V) E bs S)
    (k : (a,x,z) ∈ firstGraph (D.indicator V) F cs S) : y = z :=
  firstGraph_unique (hr.extended a) h k

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {P : Set A}

theorem ordered (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (he : Definable sourceAtoms E) (hn : bs ≠ []) (hb : ∀ b ∈ bs, b.Named sourceAtoms)
    (hs : ∀ b ∈ bs, Suitable (D.indicator V) E b) :
    (∃ n, ∀ b ∈ bs, Depth (D.indicator V) E b n) ∧ Definable sourceAtoms (graph (D.indicator V) E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph (D.indicator V) E bs S) :=
  itinerary source_tests (monotone_family hv hr) hr.extended (indicator_definable hv.definable) he hb hs hn

theorem neighborhoods (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : Definable sourceAtoms P) (hc : ContinuousOn γ (Icc 0 1))
    (hx : RegularEndpoint (Prod.fst ⁻¹' P) D V (a,γ 0)) (hy : RegularEndpoint (Prod.fst ⁻¹' P) D V (a,γ 1)) :
    Within P (D.indicator V) a γ :=
  localized_within (monotone_family hv hr) hr.extended (indicator_definable hv.definable)
    hp hc hx.continuous hy.continuous hx.regular hy.regular

theorem local_cuts (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : Definable sourceAtoms P) {M : Frechet.Gauge} (hM : M.Compatible)
    (hg : DefMap sourceAtoms (Icc 0 1) γ) (hc : ContinuousOn γ (Icc 0 1))
    (hx : RegularEndpoint (Prod.fst ⁻¹' P) D V (a,γ 0)) (hy : RegularEndpoint (Prod.fst ⁻¹' P) D V (a,γ 1)) :
    LocalWithin P M (D.indicator V) a γ :=
  exact_local_within (monotone_family hv hr) hr.extended (indicator_definable hv.definable)
    hp hM hg hc hx.continuous hy.continuous hx.regular hy.regular

end Planar

namespace Spherical

open Speissegger.Sphere Speissegger.Sphere.Itinerary

variable {A : Type} {V : A × Space → Space} {D S : Set (A × Space)}
  {a : A} {x y z : Space} {E F : Set (A × Pair)} {bs cs : List (Block A)} {γ : ℝ → Space}

theorem segment_inside {T : ℝ} :
    Segment (fun p => D.indicator V (a,p)) univ γ 0 T ↔
    (a,γ 0) ∈ D ∧ (a,γ T) ∈ D ∧ Segment (fun p => V (a,p)) (sliceAt D a) γ 0 T := by
  have h := on_domain (V := V) (a := a) (D := D) (H := univ) (γ := γ) (t := T)
  rw [univ_inter] at h
  exact h

theorem graph_inside :
    (a,x,y) ∈ graph (D.indicator V) E bs ↔ (a,x,y) ∈ E ∧ (a,x) ∈ D ∧ (a,y) ∈ D ∧
      ∃ T γ, Segment (fun p => V (a,p)) (sliceAt D a) γ 0 T ∧ γ 0 = x ∧ γ T = y ∧ Tracks a γ bs 0 T := by
  constructor
  · rintro ⟨he,T,γ,h,rfl,rfl,ht⟩
    obtain ⟨h₀,h₁,h⟩ := segment_inside.mp h
    exact ⟨he,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  rintro ⟨he,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  exact ⟨he,T,γ,segment_inside.mpr ⟨h₀,h₁,h⟩,rfl,rfl,ht⟩

theorem first_inside :
    (a,x,y) ∈ firstGraph (D.indicator V) E bs S ↔ (a,x,y) ∈ E ∧ (a,y) ∈ S ∧
      (a,x) ∈ D ∧ (a,y) ∈ D ∧ ∃ T γ, Segment (fun p => V (a,p)) (sliceAt D a) γ 0 T ∧
        γ 0 = x ∧ γ T = y ∧ Tracks a γ bs 0 T ∧ ∀ q ∈ Ioo 0 T, (a,γ q) ∉ S := by
  constructor
  · rintro ⟨he,hs,T,γ,h,rfl,rfl,ht⟩
    obtain ⟨h₀,h₁,h⟩ := segment_inside.mp h
    exact ⟨he,hs,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  rintro ⟨he,hs,h₀,h₁,T,γ,h,rfl,rfl,ht⟩
  exact ⟨he,hs,T,γ,segment_inside.mpr ⟨h₀,h₁,h⟩,rfl,rfl,ht⟩

theorem first_unique (hr : RegularDomain D V)
    (h : (a,x,y) ∈ firstGraph (D.indicator V) E bs S)
    (k : (a,x,z) ∈ firstGraph (D.indicator V) F cs S) : y = z :=
  firstGraph_unique (hr.extended_tangent a) (fun _ hn => hr.extended a hn) h k

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {P : Set A}

theorem ordered (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (he : Definable sourceAtoms E) (hn : bs ≠ []) (hb : ∀ b ∈ bs, b.Named sourceAtoms)
    (hs : ∀ b ∈ bs, Suitable (D.indicator V) E b) :
    (∃ n, ∀ b ∈ bs, Depth (D.indicator V) E b n) ∧ Definable sourceAtoms (graph (D.indicator V) E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph (D.indicator V) E bs S) :=
  (projections hv hr).itinerary he hb hs hn

theorem neighborhoods (hv : Subanalytic.Global (graphOn D V)) (hr : RegularDomain D V)
    (hp : Definable sourceAtoms P) (hc : ContinuousOn γ (Icc 0 1)) (hxg : γ 0 ∈ globe) (hyg : γ 1 ∈ globe)
    (hx : RegularEndpoint (P ×ˢ globe) D V (a,γ 0)) (hy : RegularEndpoint (P ×ˢ globe) D V (a,γ 1)) :
    Localized P (D.indicator V) a γ :=
  (projections hv hr).localized hp hx.continuous hy.continuous hc hxg hyg hx.regular hy.regular

end Spherical

end Speissegger.COne
