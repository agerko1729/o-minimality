module

public import PeriodRelativeBettiMotion.Match
public import PeriodRelativeBettiMotion.Scale

@[expose] public section

/-!
# Open conditions for bounding the separation of moving finite configurations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter
open scoped Topology Classical

variable {B : Type} [TopologicalSpace B] {A D : B → Config} {R : B → ℝ}

theorem Tracks.tuple (h : Tracks A) {ι : Type} [Fintype ι] {f : ι → ℂ}
    {b : B} (hf : ∀ i, f i ∈ A b) {P : B → (ι → ℂ) → Prop} (hp : ∀ᶠ z in 𝓝 (b,f), P z.1 z.2) :
    ∀ᶠ c in 𝓝 b, ∃ g, (∀ i, g i ∈ A c) ∧ P c g := by
  obtain ⟨u,hu,v,hv,he⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨r,hr,hs⟩ := Metric.eventually_nhds_iff.mp hv
  have hh : ∀ᶠ c in 𝓝 b, ∀ i, ∃ y ∈ A c, dist y (f i) < r :=
    eventually_all.mpr fun i => h.lower b _ (hf i) _ (Metric.ball_mem_nhds _ hr)
  filter_upwards [hu,hh] with c hc hh
  choose g hg ht using hh
  exact ⟨g,hg,he (a := (c,g)) ⟨hc,hs ((dist_pi_lt_iff hr).mpr ht)⟩⟩

def Packed (S : Config) (k : ℕ) (r : ℝ) := ∃ T ⊆ S, k ≤ T.card ∧ Apart T r

theorem packed_zero (S : Config) (k : ℕ) : Packed S k 0 ↔ k ≤ S.card := by
  constructor
  · rintro ⟨_,h,hc,_⟩
    exact hc.trans (Finset.card_le_card h)
  · intro h
    refine ⟨S,le_rfl,h,fun _ _ _ _ hn => ?_⟩
    simpa using dist_pos.mpr hn

theorem packed_apart {S : Config} {k : ℕ} {r : ℝ} (h : Packed S k r) (he : S.card ≤ k) : Apart S r := by
  obtain ⟨T,hT,hk,ht⟩ := h
  exact Finset.eq_of_subset_of_card_le hT (he.trans hk) ▸ ht

theorem open_packed (h : Tracks A) (k : ℕ) (hr : Continuous R) :
    IsOpen {b | Packed (A b) k (R b)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro b ⟨T,hT,hk,ht⟩
  let f : ↥T → ℂ := Subtype.val
  let P (c : B) (g : ↥T → ℂ) := ∀ i j, i ≠ j → max 0 (16*R c) < dist (g i) (g j)
  have hp : ∀ᶠ z in 𝓝 (b,f), P z.1 z.2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hn : i = j
    · exact .of_forall fun _ h => (h hn).elim
    have hd : f i ≠ f j := fun e => hn (Subtype.ext e)
    have hh := max_lt (dist_pos.mpr hd) (ht _ i.2 _ j.2 hd)
    have hc : IsOpen {z : B × (↥T → ℂ) | max 0 (16 * R z.1) < dist (z.2 i) (z.2 j)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    exact (show ∀ᶠ z in 𝓝 (b,f), max 0 (16 * R z.1) < dist (z.2 i) (z.2 j) from
      hc.mem_nhds hh).mono fun _ hz _ => hz
  filter_upwards [h.tuple (P := P) (fun i : ↥T => hT i.2) hp] with c hc
  obtain ⟨g,hg,he⟩ := hc
  have hi : Function.Injective g := fun i j eq => by
    by_contra hn
    exact (dist_pos.mp ((le_max_left _ _).trans_lt (he i j hn))) eq
  refine ⟨T.attach.image g,?_,?_,?_⟩
  · intro y hy
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact hg j
  · rwa [Finset.card_image_of_injective _ hi,Finset.card_attach]
  · intro x hx y hy hn
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
    exact (le_max_right _ _).trans_lt (he i j (fun eq => hn (congrArg g eq)))

theorem open_near (ha : Tracks A) (hd : Tracks D) (hr : Continuous R) :
    IsOpen {b | Near (A b) (D b) (R b)} := by
  refine isOpen_iff_mem_nhds.mpr fun b hb => ha.every (P := fun c x => ∃ y ∈ D c, dist x y < R c / 2) ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := hb x hx
  have hp : IsOpen {z : (B × ℂ) × ℂ | dist z.1.2 z.2 < R z.1.1 / 2} := isOpen_lt (by fun_prop) (by fun_prop)
  exact (hd.comp continuous_fst).some (P := fun p y => dist p.2 y < R p.1 / 2) hy (hp.mem_nhds he)

end SharpPeriods.RelativeBetti.Motion
