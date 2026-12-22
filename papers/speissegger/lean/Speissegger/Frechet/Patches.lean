module

public import Speissegger.Frechet.Itinerary
public import Speissegger.Frechet.Rescale

@[expose] public section

/-!
# Independent analytic charts for consecutive visits

The phase domains may differ from one visit to the next.
Fréchet comparisons are made in the original plane.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Itinerary

set_option autoImplicit false

variable {M : Gauge} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {B : Set A} {V : A × Plane → Plane} {O : Set Plane}
    {P Q : Relation A} {K L : Set (A × Plane)} {γ : A → ℝ → Plane}
    {E : Set (A × Ends)} {bs : List (Block A)} {S : Set (A × Plane)} {n : ℕ}

def Charted (V : A × Plane → Plane) (B : Set A) (b : Block A) :=
  b.Named sourceAtoms ∧ ∃ O, Rules V B O ∧ Contained B O b

theorem charted_stop (hk : ∀ b ∈ bs, Charted V B b) (hS : Definable sourceAtoms S) :
    ∀ b ∈ stop S bs, Charted V B b := by
  induction bs with
  | nil => simp [stop]
  | cons b bs ih =>
    intro k hm
    rcases List.mem_cons.mp hm with rfl | hm
    · obtain ⟨hb,O,hr,hc⟩ := hk b (by simp)
      refine ⟨stopBlock_named hb hS _,O,hr,fun a ha z hz => hc a ha ?_⟩
      rcases hz with (hx | hi) | hy
      · exact .inl (.inl hx)
      · exact .inl (.inr hi.1)
      exact .inr hy.1
    exact ih (fun l hl => hk l (List.mem_cons_of_mem _ hl)) k hm

theorem Named.enclose (h : Named B O P) (hk : Definable sourceAtoms K) (hl : Definable sourceAtoms L)
    (hs : ∀ a ∈ B, sliceAt K a ⊆ O) (ht : ∀ a ∈ B, sliceAt L a ⊆ O) :
    Named B univ (fun a e x y s t => (a,y) ∈ L ∧ (a,x) ∈ K ∧ P a e x y s t) := by
  refine ⟨fun h' => h.le h'.2.2,?_⟩
  let p := DefMap.var (T := sourceAtoms) (X := Trip A)
  convert ((p.fst.fst.pair p.fst.snd.snd).test hl).inter (h.inlet hk).named using 1
  apply Set.ext
  intro w
  constructor
  · rintro ⟨⟨⟨ha,_,_⟩,hh⟩,hl,hk,hp⟩
    exact ⟨hl,⟨⟨ha,hs _ ha hk,ht _ ha hl⟩,hh⟩,hk,hp⟩
  rintro ⟨hl,⟨⟨ha,_,_⟩,hh⟩,hk,hp⟩
  exact ⟨⟨⟨ha,mem_univ _,mem_univ _⟩,hh⟩,hl,hk,hp⟩

theorem Named.follow (h : Named B O P) (k : Named B univ Q) (hk : Definable sourceAtoms K)
    (hl : Definable sourceAtoms L) (hs : ∀ a ∈ B, sliceAt K a ⊆ O) (ht : ∀ a ∈ B, sliceAt L a ⊆ O) :
    Named B univ (Frechet.compose L (fun a e x y s t => (a,x) ∈ K ∧ P a e x y s t) Q) := by
  have hh := (h.enclose hk hl hs ht).compose k .full (fun _ _ => subset_univ _)
  convert hh using 1
  funext a e x y s t
  simp only [Frechet.compose,mem_univ,true_and,and_assoc]

theorem named_patches (hb : Definable sourceAtoms B) (hg : Reference B γ)
    (hk : ∀ b ∈ bs, Charted V B b) (n : ℕ) :
    Named B univ (fun a ε => Word M (γ a) (field V a) a n ε bs) := by
  induction bs with
  | nil =>
    let p := DefMap.var (T := sourceAtoms) (X := Trip A)
    have hh : Definable sourceAtoms (trips B univ) := by
      convert (p.fst.fst.test hb).inter (def_square p.snd.fst) using 1
      ext w
      simp [trips,domain]
    exact ⟨fun hm => hm.2.le,
      hh.inter ((def_eq p.fst.snd.fst p.fst.snd.snd).inter (def_eq p.snd.fst.fst p.snd.fst.snd))⟩
  | cons b bs ih =>
    obtain ⟨hd,O,h,hs⟩ := hk b (by simp)
    have hp := h.named_matching (M := M) hg hd.inside (fun a ha _ hw => hs a ha (.inl (.inr hw))) n
    have hq := ih (fun k hm => hk k (List.mem_cons_of_mem _ hm))
    exact hp.follow hq hd.inlet hd.outlet (fun a ha _ hw => hs a ha (.inl (.inl hw)))
      (fun a ha _ hw => hs a ha (.inr hw))

theorem patch_passages (hb : Definable sourceAtoms B) (hg : Reference B γ)
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B) (hn : bs ≠ [])
    (hk : ∀ b ∈ bs, Charted V B b) (hd : ∀ b ∈ bs, SplitDepth V E b n)
    (hS : Definable sourceAtoms S) : Definable sourceAtoms (passages M V γ E bs S) :=
  named_passages hE he hn hd (fun _ _ _ _ => subset_univ _) (named_patches hb hg (charted_stop hk hS) n)

theorem Frame.charted (F : Frame) (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall F.center F.radius)) {r : ℝ} (hs : r ≤ F.radius) :
    Charted V B (ballBlock r F.center) := by
  refine ⟨ballBlock_named _ _,_,F.rules hB hb ha,fun a _ z hz => Metric.ball_subset_ball hs ?_⟩
  rcases hz with (hx | hx) | hx <;> exact hx

end Speissegger.Frechet
