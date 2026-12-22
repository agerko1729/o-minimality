module

public import Speissegger.Frechet.Compose
public import Speissegger.Frechet.Words

@[expose] public section

/-! # Testing the matching certificate in the common expansion -/

noncomputable section
open Set Dulac Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Hilbert16.Assembly
set_option autoImplicit false

variable {M : Gauge} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {O : Set Plane} {H : Set (A × Plane)}
  {γ : A → ℝ → Plane}

structure Reference (B : Set A) (γ : A → ℝ → Plane) : Prop where
  named : DefMap sourceAtoms (B ×ˢ I) (fun v => γ v.1 v.2)
  cont : ∀ a ∈ B, ContinuousOn (γ a) I

theorem reference_const (hb : Definable sourceAtoms B) {γ : ℝ → Plane}
    (hg : DefMap sourceAtoms I γ) (hc : ContinuousOn γ I) : Reference B (fun _ => γ) := by
  have ht := def_prod hb (def_interval (DefMap.var (T := sourceAtoms) (X := ℝ)))
  exact ⟨hg.comp (DefMap.var.snd.restrict ht (subset_univ _)) (fun _ h => h.2),fun _ _ => hc⟩

variable (h : Rules V B O) (hg : Reference B γ)
include h hg

theorem Rules.named_arm (hh : Definable sourceAtoms H) (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (i : Bool) :
    Named B O (fun a => Arm M (γ a) (field V a) (sliceAt H a) i) := by
  refine ⟨fun h => h.1.le,?_⟩
  let D := {p : Trip A | p.1 ∈ rays V B O H i ∧ p.2.1 ∈ square ∧ p.2.1.1 < p.2.1.2}
  let z := DefMap.var (T := sourceAtoms) (X := Trip A)
  have hD : Definable sourceAtoms D := (z.fst.test (h.named_rays hh hs i)).inter
    ((def_square z.snd.fst).inter (z.snd.fst.fst.less z.snd.fst.snd))
  let u := DefMap.var (T := sourceAtoms) (X := Trip A × ℝ)
  let l := fun p : Trip A => linear p.2.1.1 p.2.1.2
  let p := fun w : Trip A × ℝ => γ w.1.1.1 (l w.1 w.2)
  let q := fun w : Trip A × ℝ => Frechet.arc V O i w.1.1 w.2
  have hI := def_prod hD (def_interval (DefMap.var (T := sourceAtoms) (X := ℝ)))
  have hl (w : Trip A) (hw : w ∈ D) : MapsTo (l w) I I :=
    fun _ ht => Icc_subset_Icc hw.2.1.1.1 hw.2.1.2.2 ((change_linear hw.2.2).maps ht)
  have hp : DefMap sourceAtoms (D ×ˢ I) p := by
    have hm := u.fst.fst.fst.pair (def_linear u.fst.snd.fst.fst u.fst.snd.fst.snd u.snd)
    exact hg.named.comp (hm.restrict hI (subset_univ _))
      (fun w hw => ⟨hw.1.1.1.1,hl w.1 hw.1 hw.2⟩)
  have hq : DefMap sourceAtoms (D ×ˢ I) q := by
    exact (h.arc hh hs i).comp ((u.fst.fst.pair u.snd).restrict hI (subset_univ _))
      (fun _ hw => ⟨hw.1.1,hw.2⟩)
  have hc (w) (hw : w ∈ D) : ContinuousOn (fun t => p (w,t)) I :=
    (hg.cont _ hw.1.1.1).comp (change_linear hw.2.2).cont (hl w hw)
  have hk (w) (hw : w ∈ D) : ContinuousOn (fun t => q (w,t)) I :=
    (hw.1.2.shape (h.analytic _ hw.1.1.1) hw.1.1.2.1 hw.1.1.2.2 (hs _ hw.1.1.1)).1
  have hd := M.measure hD hp hq hc hk
  let c := DefMap.var (T := sourceAtoms) (X := ℝ × ℝ)
  have ht := (hd.pair (z.snd.snd.restrict hD (subset_univ _))).preimage (c.fst.less c.snd)
  convert ht using 1
  apply Set.ext
  intro w
  constructor
  · rintro ⟨⟨hw,hb⟩,ha⟩
    have hi := (arm_iff (h.analytic _ hw.1) hw.2.1 hw.2.2 (hs _ hw.1) ha.1).mp ha
    have hmem : w ∈ D := ⟨⟨hw,hi.1⟩,hb,ha.1⟩
    exact ⟨hmem,(distance_lt (M.continuous.comp_continuousOn (hc w hmem)) (M.continuous.comp_continuousOn (hk w hmem)) _).mpr hi.2⟩
  rintro ⟨hw,hd⟩
  have hn := (distance_lt (M.continuous.comp_continuousOn (hc w hw)) (M.continuous.comp_continuousOn (hk w hw)) _).mp hd
  exact ⟨⟨hw.1.1,hw.2.1⟩,(arm_iff (h.analytic _ hw.1.1.1) hw.1.1.2.1 hw.1.1.2.2
    (hs _ hw.1.1.1) hw.2.2).mpr ⟨hw.1.2,hn⟩⟩

theorem Rules.named_matching (hh : Definable sourceAtoms H) (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (n : ℕ) :
    Named B O (fun a ε => Matching M (γ a) (field V a) (sliceAt H a) ε n) := by
  induction n with
  | zero =>
    have hm := (h.named_arm (M := M) hg hh hs false).either (h.named_arm (M := M) hg hh hs true)
    simpa only [Matching,Bool.exists_bool] using hm
  | succ n ih =>
    exact ih.either (ih.compose ih hh hs)

omit h hg in
def Contained (B : Set A) (O : Set Plane) (b : Itinerary.Block A) :=
  ∀ a ∈ B, sliceAt (b.inlet ∪ b.inside ∪ b.outlet) a ⊆ O

theorem Rules.named_word {bs : List (Itinerary.Block A)}
    (hb : ∀ b ∈ bs, b.Named sourceAtoms ∧ Contained B O b) (n : ℕ) :
    Named B O (fun a ε => Word M (γ a) (field V a) a n ε bs) := by
  induction bs with
  | nil => exact h.named_identity
  | cons b bs ih =>
    obtain ⟨hd,hs⟩ := hb b (by simp)
    have hp := h.named_matching (M := M) hg hd.inside (fun a ha _ hw => hs a ha (.inl (.inr hw))) n
    have hq := ih (fun k hk => hb k (List.mem_cons_of_mem _ hk))
    exact (hp.inlet hd.inlet).compose hq hd.outlet (fun a ha _ hw => hs a ha (.inr hw))

end Speissegger.Frechet
