module

public import Speissegger.COne.Paths
public import Speissegger.Correspondence.Pole

@[expose] public section

/-!
# A fixed finite grid of possible poles

The grid works simultaneously for an entire definable family, even
if only some fibres have empty interior in the chart. The sizes of
the two sides bound exceptional abscissas and finite vertical fibres.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.SphereCycles
open Sphere COne

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Set Atom}

theorem finite_fibres {D : Set (A × ℝ)} (ht : Tests L) (hd : Definable L D) :
    ∃ n : ℕ, ∀ a, (sliceAt D a).Finite → (sliceAt D a).encard ≤ n := by
  obtain ⟨n,hn⟩ := family_bound ht hd
  refine ⟨n,fun a hf => ?_⟩
  let V := sliceAt D a
  have hi : InjOn (connectedComponentIn V) V := by
    intro x hx y hy he
    exact hf.countable.isTotallyDisconnected _ (connectedComponentIn_subset V x)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) (he.symm ▸ mem_connectedComponentIn hy)
  change V.encard ≤ n
  rw [← hi.encard_image]
  exact hn a

theorem avoid_small {S : Set ℝ} {n : ℕ} (h : S.encard ≤ n) : ∃ i : Fin (n+1), (i.val:ℝ) ∉ S := by
  by_contra! hn
  have hs : (fun k : ℕ => (k:ℝ)) '' {k | k < n+1} ⊆ S := by
    rintro _ ⟨k,hk,rfl⟩
    exact hn ⟨k,hk⟩
  have he := (encard_mono hs).trans h
  rw [Nat.cast_injective.encard_image,Nat.encard_range] at he
  have hj : n+1 ≤ n := by exact_mod_cast he
  omega

theorem finite_frames {D : Set (A × Space)} (ht : Tests L) (hd : Definable L D) :
    ∃ F : Finset Space, (↑F : Set Space) ⊆ globe ∧
      ∀ a, interior (embed ⁻¹' sliceAt D a) = ∅ → ∃ n ∈ F, pole n ∉ sliceAt D a := by
  classical
  let S := {w : A × Plane | (w.1,embed w.2) ∈ D}
  let p := DefMap.var (T := L) (X := A × Plane)
  have hS : Definable L S := (p.fst.pair (embed_definable p.snd)).test hd
  obtain ⟨k,hk⟩ := finite_fibres ht (towers_definable hS)
  obtain ⟨m,hm⟩ := finite_bound ht (heights_definable (ground_definable hS)) (ground_finite ht hS)
  let grid := fun z : Fin (k+1) × Fin (m+1) => embed ((z.1.val:ℝ),(z.2.val:ℝ))
  choose f hf he using fun z => exists_frame (show grid z ∈ globe from embed_mem _)
  refine ⟨Finset.univ.image f,?_,fun a ha => ?_⟩
  · intro n hn
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hn
    exact hf z
  obtain ⟨x,hx⟩ := avoid_small (hk a (towers_finite ht hS a ha))
  obtain ⟨y,hy⟩ := avoid_small (hm (a,(x.val:ℝ)))
  refine ⟨f (x,y),Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩,?_⟩
  rw [he]
  exact fun hz => hy ⟨hz,hx⟩

end Speissegger.SphereCycles
