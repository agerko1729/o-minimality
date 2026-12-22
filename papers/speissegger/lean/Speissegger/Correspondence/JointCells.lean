module

public import Speissegger.Correspondence.Transitions
public import Speissegger.Correspondence.Nonseparating

/-!
# Arbitrary families of planar and linear spherical cells

Shapes may vary from fibre to fibre. The family does not need
to carry a choice of homeomorphisms.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere


variable {ι A : Type} [Finite ι] [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Space → Space} {W : Set (A × Space)} {C : ι → Set (A × Space)}

theorem intrinsic_progression_over (hb : Definable sourceAtoms B) (hB : IsCompact B)
    (ha : Intrinsic B V) (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hc : ∀ i, Definable sourceAtoms (C i))
    (hd : ∀ i, Disjoint W (C i))
    (hn : ∀ i a, a ∈ B → IsPreconnected (globe \ sliceAt (C i) a)) :
    DefMap sourceAtoms univ (familyForward V (W ∩ (B ×ˢ globe)) (fun i => C i ∩ (B ×ˢ globe))) := by
  let D := B ×ˢ globe
  have hD := surface_definable hb
  have hr (a) : SmoothWithin (sliceAt D a) (fun z => V (a,z)) :=
    fun p hp hd => (ha.ambient_slice hd.1 p hp).contDiffAt
  refine progression_of_returns hr hw hd fun i => ?_
  let T := outside (C i) ∩ D
  have hT : Definable sourceAtoms T := (outside_definable (hc i)).inter hD
  have he (a) (ha : a ∈ B) : sliceAt T a = globe \ sliceAt (C i) a := by
    ext z
    change (((a ∈ univ ∧ z ∈ globe) ∧ (a,z) ∉ C i) ∧ a ∈ B ∧ z ∈ globe) ↔
      (z ∈ globe ∧ (a,z) ∉ C i)
    exact ⟨fun h => ⟨h.1.1.2,h.1.2⟩,fun h => ⟨⟨⟨mem_univ _,h.1⟩,h.2⟩,ha,h.1⟩⟩
  refine intrinsic_returns hB hb ha ht hT ((hc i).inter hD) inter_subset_right ?_ ?_
  · intro a ha
    rw [he a ha]
    exact hn i a ha
  exact fun _ _ => disjoint_left.mpr fun _ h₁ h₂ => h₂.1.2 h₁.1

theorem intrinsic_progression (hb : Definable sourceAtoms B) (hB : IsCompact B)
    (ha : Intrinsic B V) (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hc : ∀ i, Definable sourceAtoms (C i))
    (hsw : W ⊆ B ×ˢ globe) (hsc : ∀ i, C i ⊆ B ×ˢ globe)
    (hd : ∀ i, Disjoint W (C i))
    (he : ∀ i a, a ∈ B → sliceAt (C i) a = ∅ ∨
      Nonempty (ℝ ≃ₜ sliceAt (C i) a) ∨ Nonempty (Plane ≃ₜ sliceAt (C i) a)) :
    DefMap sourceAtoms univ (familyForward V W C) := by
  have hn (i) (a) (ha : a ∈ B) : IsPreconnected (globe \ sliceAt (C i) a) :=
    cell_complement (fun _ h => (hsc i h).2) (he i a ha)
  have h := intrinsic_progression_over hb hB ha ht hw hc hd hn
  have hC : (fun i => C i ∩ (B ×ˢ globe)) = C :=
    funext fun i => inter_eq_left.mpr (hsc i)
  rwa [inter_eq_left.mpr hsw,hC] at h

end Speissegger.Sphere
