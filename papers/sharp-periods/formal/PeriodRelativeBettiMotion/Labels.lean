module

public import PeriodRelativeBettiMotion.Extension

@[expose] public section

/-!
# Simultaneous isotopy extension for overlapping labeled configurations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter unitInterval
open scoped Topology Classical

section

variable {B : Type} [TopologicalSpace B] {A : B → Config} (h : Tracks A)

include h in
theorem Tracks.same [PreconnectedSpace B] (S : Config) (hs : ∀ b, A b ⊆ S) (a b : B) : A a = A b := by
  have ho (z : ℂ) : IsClopen {c | z ∈ A c} := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun c hc => ?_
      have e := h.upper c (· ≠ z) (fun w hw => eventually_ne_nhds (fun eq => hc (eq ▸ hw)))
      exact e.mono fun d hd he => hd z he rfl
    · refine isOpen_iff_mem_nhds.mpr fun c hc => ?_
      have hz := h.lower c z hc (· ∉ S.erase z)
        ((S.erase z).isClosed.isOpen_compl.mem_nhds (Finset.notMem_erase _ _))
      filter_upwards [hz] with d hd
      obtain ⟨w,hw,he⟩ := hd
      have eq : w = z := not_ne_iff.mp (fun hn => he (Finset.mem_erase.mpr ⟨hn,hs d hw⟩))
      exact eq ▸ hw
  ext z
  constructor
  · intro ha
    exact (show b ∈ {c | z ∈ A c} from (ho z).eq_univ ⟨a,ha⟩ ▸ mem_univ b)
  · intro hb
    exact (show a ∈ {c | z ∈ A c} from (ho z).eq_univ ⟨b,hb⟩ ▸ mem_univ a)

theorem Tracks.union {ι : Type} (s : Finset ι) (G : ι → B → Config) (hg : ∀ i ∈ s, Tracks (G i)) :
    Tracks (fun b => s.biUnion (fun i => G i b)) where
  upper b P e := by
    have hh : ∀ᶠ c in 𝓝 b, ∀ i ∈ s, ∀ y ∈ G i c, P y :=
      (eventually_all_finset _).mpr (fun i hi => (hg i hi).upper b _ (fun _ hx =>
        e _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)))
    filter_upwards [hh] with _ hc y hy
    obtain ⟨i,hi,hiy⟩ := Finset.mem_biUnion.mp hy
    exact hc i hi y hiy
  lower b x hx P hp := by
    obtain ⟨i,hi,hix⟩ := Finset.mem_biUnion.mp hx
    filter_upwards [(hg i hi).lower b x hix P hp] with _ hh
    obtain ⟨y,hy,he⟩ := hh
    exact ⟨y,Finset.mem_biUnion.mpr ⟨i,hi,hy⟩,he⟩

end

variable {B : Type} [MetricSpace B] {A D : B × I → Config} (F : Action (B × I) ℂ)

theorem preserves (h₀ : ∀ b, F.e (b,0) = Equiv.refl ℂ)
    (hF : ∀ b t, (A (b,0)).image (F.e (b,t)) = A (b,t))
    (hd : Tracks D) (hs : ∀ p, D p ⊆ A p) (b : B) (t : I) :
    (D (b,0)).image (F.e (b,t)) = D (b,t) := by
  have h (u : I) : residual D F (b,u) ⊆ A (b,0) := by
    have he := Finset.image_subset_image (f := (F.e (b,u)).symm) (hs (b,u))
    rw [← hF b u,Finset.image_image] at he
    simpa [residual] using he
  have ht : Tracks (fun u : I => residual D F (b,u)) :=
    (hd.image F.reverse).comp (continuous_const.prodMk continuous_id)
  have e : residual D F (b,t) = D (b,0) := (ht.same _ h t 0).trans (by simp [residual,h₀ b])
  rw [← e,restore]

/-- Uniformly bounded finite configurations may change cardinality
transversely. Every continuous subconfiguration is carried along
by the same extension, without a separate cardinality condition. -/
theorem labeled (h : Tracks A) (hc : ConstantCount A) (n : ℕ) (hn : ∀ b, count A b ≤ n) :
    ∃ G : Action (B × I) ℂ, (∀ b, G.e (b,0) = Equiv.refl ℂ) ∧
      ∀ (D : B × I → Config), Tracks D → (∀ p, D p ⊆ A p) →
        ∀ b t, (D (b,0)).image (G.e (b,t)) = D (b,t) := by
  obtain ⟨G,h₀,hG⟩ := extend A h hc n hn
  exact ⟨G,h₀,fun _ hd hs => preserves G h₀ hG hd hs⟩

end SharpPeriods.RelativeBetti.Motion
