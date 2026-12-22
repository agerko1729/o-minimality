module

public import Speissegger.Frechet.Tests

@[expose] public section

/-! # Exact oriented neighborhoods with an itinerary and optional obstacles -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Itinerary

set_option autoImplicit false

variable {M : Gauge} {A : Type} {B : Set A} {V : A × Plane → Plane} {E : Set (A × Ends)}
  {bs : List (Block A)} {b : Block A} {S : Set (A × Plane)} {γ : A → ℝ → Plane}
  {O : Set Plane} {n : ℕ}

/-- The last coordinate is a strict tolerance. The open portion
of the solution avoids S. Take S empty for ordinary passages, or
require the endpoint to belong to S for first positive hits. -/
def passages (M : Gauge) (V : A × Plane → Plane) (γ : A → ℝ → Plane) (E : Set (A × Ends))
    (bs : List (Block A)) (S : Set (A × Plane)) : Set ((A × Ends) × ℝ) :=
  {w | w.1 ∈ E ∧ ∃ T η, Segment (field V w.1.1) univ η 0 T ∧ η 0 = w.1.2.1 ∧ η T = w.1.2.2 ∧
    Tracks w.1.1 η bs 0 T ∧ (∀ q ∈ Ioo 0 T, (w.1.1,η q) ∉ S) ∧
    Close M (γ w.1.1) η 0 1 0 T w.2}

theorem passages_iff (w : (A × Ends) × ℝ) : w ∈ passages M V γ E bs S ↔
    w.1 ∈ E ∧ TracksNear M (γ w.1.1) (field V w.1.1) w.1.1 (stop S bs) w.2 w.1.2.1 w.1.2.2 0 1 := by
  constructor
  · rintro ⟨he,T,η,h,hx,hy,ht,ho,hn⟩
    exact ⟨he,T,η,h,hx,hy,(tracks_stop_iff S).mpr ⟨ht,ho⟩,hn⟩
  rintro ⟨he,T,η,h,hx,hy,ht,hn⟩
  obtain ⟨ht,ho⟩ := (tracks_stop_iff S).mp ht
  exact ⟨he,T,η,h,hx,hy,ht,ho,hn⟩

theorem depth_stop (hd : ∀ b ∈ bs, SplitDepth V E b n) : ∀ b ∈ stop S bs, SplitDepth V E b n := by
  induction bs with
  | nil => simp [stop]
  | cons b bs ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact fun a η T s t h he hs hst ht hx hi hy =>
        hd b (by simp) a η T s t h he hs hst ht hx (fun q hq => (hi q hq).1) hy.1
    exact ih (fun l hl => hd l (List.mem_cons_of_mem _ hl)) k hk

theorem contained_of_boxed (h : Analytic.Boxed B b) : Contained B (Metric.ball 0 1) b := by
  intro a ha z hz
  rcases hz with (hx | hi) | hy
  · exact h.inlet a ha hx
  · exact h.inside a ha hi
  exact h.outlet a ha hy

theorem word_domain {a : A} {x y : Plane} {s t e : ℝ} (ha : a ∈ B)
    (hk : ∀ b ∈ bs, Contained B O b) (hn : bs ≠ [])
    (h : Word M (γ a) (field V a) a n e bs x y s t) : (a,x,y) ∈ domain B O := by
  induction bs generalizing x s with
  | nil => exact (hn rfl).elim
  | cons b bs ih =>
    obtain ⟨w,hy,⟨hx,_⟩,h⟩ := h
    refine ⟨ha,hk b (by simp) a ha (.inl (.inl hx)),?_⟩
    by_cases he : bs = []
    · subst bs
      rw [← h.1]
      exact hk b (by simp) a ha (.inr hy)
    exact (ih (fun k hm => hk k (List.mem_cons_of_mem _ hm)) he h).2.2

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem contained_stop (hk : ∀ b ∈ bs, b.Named sourceAtoms ∧ Contained B O b)
    (hS : Definable sourceAtoms S) : ∀ b ∈ stop S bs, b.Named sourceAtoms ∧ Contained B O b := by
  induction bs with
  | nil => simp [stop]
  | cons b bs ih =>
    intro k hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨hb,hc⟩ := hk b (by simp)
      refine ⟨stopBlock_named hb hS _,fun a ha z hz => hc a ha ?_⟩
      rcases hz with (hx | hi) | hy
      · exact .inl (.inl hx)
      · exact .inl (.inr hi.1)
      exact .inr hy.1
    exact ih (fun l hl => hk l (List.mem_cons_of_mem _ hl)) k hm

theorem named_passages (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B)
    (hn : bs ≠ []) (hd : ∀ b ∈ bs, SplitDepth V E b n)
    (hk : ∀ b ∈ stop S bs, Contained B O b)
    (hw : Named B O (fun a e => Word M (γ a) (field V a) a n e (stop S bs))) :
    Definable sourceAtoms (Frechet.passages M V γ E bs S) := by
  let z := DefMap.var (T := sourceAtoms) (X := (A × Ends) × ℝ)
  have ht := (z.fst.test hE).inter ((z.fst.pair ((DefMap.const ((0,1):Pair)).pair z.snd)).test hw.named)
  convert ht using 1
  apply Set.ext
  rintro ⟨⟨a,x,y⟩,e⟩
  rw [passages_iff]
  refine and_congr_right fun hem => ?_
  have hne := stop_ne_nil S hn
  have hj := word_iff (M := M) (γ := γ a) (ε := e) hem (depth_stop hd) hne zero_lt_one
  constructor
  · intro ht
    have hw := hj.mpr ht
    exact ⟨⟨word_domain (he hem) hk hne hw,⟨le_rfl,zero_le_one⟩,zero_le_one,le_rfl⟩,hw⟩
  exact fun hw => hj.mp hw.2

theorem Rules.passages (h : Rules V B O) (hg : Reference B γ)
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B) (hn : bs ≠ [])
    (hk : ∀ b ∈ bs, b.Named sourceAtoms ∧ Contained B O b)
    (hd : ∀ b ∈ bs, SplitDepth V E b n) (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (Frechet.passages M V γ E bs S) := by
  have hh := contained_stop hk hS
  exact named_passages hE he hn hd (fun b hm => (hh b hm).2) (h.named_word hg hh n)

theorem analytic_passages (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) (hg : Reference B γ)
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B) (hn : bs ≠ [])
    (hk : ∀ b ∈ bs, b.Named sourceAtoms ∧ Analytic.Boxed B b ∧ Suitable V E b)
    (hS : Definable sourceAtoms S) : Definable sourceAtoms (Frechet.passages M V γ E bs S) := by
  obtain ⟨n,hd⟩ := analytic_split hB hb ha he hk
  exact (analytic_rules hB hb ha).passages hg hE he hn
    (fun b h => ⟨(hk b h).1,contained_of_boxed (hk b h).2.1⟩) hd hS

theorem polynomial_passages {d : ℕ} (hp : PolynomialFamily d V) (hv : DefMap sourceAtoms univ V)
    (hg : Reference univ γ) (hE : Definable sourceAtoms E) (hn : bs ≠ [])
    (hk : ∀ b ∈ bs, b.Named sourceAtoms ∧ Suitable V E b)
    (hS : Definable sourceAtoms S) : Definable sourceAtoms (Frechet.passages M V γ E bs S) := by
  have hb : PlanarBound sourceAtoms := by
    intro X _ _ _ U hU
    exact family_bound source_tests hU
  obtain ⟨n,hd⟩ := polynomial_split hb hp hv (fun b h => (hk b h).1.ambient) (fun b h => (hk b h).2)
  exact (polynomial_rules hp hv).passages hg hE (fun _ _ => mem_univ _) hn
    (fun b h => ⟨(hk b h).1,fun _ _ => subset_univ _⟩) hd hS

end Speissegger.Frechet
