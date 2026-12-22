module

public import Speissegger.COne.Read
public import Speissegger.Frechet.Itinerary
public import Speissegger.Recovery.Universal

@[expose] public section

/-!
# Definable matching along C¹ trajectories

This extends the chart tests of Frechet.Graph and
Frechet.Tests. The physical matching and its first-order
comparison are unchanged.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
open Speissegger.Itinerary Speissegger.Frechet

namespace Speissegger.COne.Planar

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {O : Set Plane}

structure SmoothRules (V : A × Plane → Plane) (B : Set A) (O : Set Plane) : Prop where
  base : Definable sourceAtoms B
  phase : Definable sourceAtoms O
  regular : ∀ a ∈ B, RegularOn (field V a) O
  mono : ∀ i : Bool, ∀ U : Set ((A × Ends) × Plane), Definable sourceAtoms U →
    U ⊆ (Prod.fst ⁻¹' B) ×ˢ O → Definable sourceAtoms (Cone.mono (Lift V) U (Geometry.axis i))

theorem SmoothRules.domain (h : SmoothRules V B O) : Definable sourceAtoms (domain B O) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  exact (p.fst.test h.base).inter ((p.snd.fst.test h.phase).inter (p.snd.snd.test h.phase))

theorem SmoothRules.named_rays (h : SmoothRules V B O) {H : Set (A × Plane)} (hh : Definable sourceAtoms H)
    (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (i : Bool) : Definable sourceAtoms (rays V B O H i) := by
  let H' := {w : (A × Ends) × Plane | w.1 ∈ Frechet.domain B O ∧
    ((w.1.1,w.2) ∈ H ∨ w.2 = w.1.2.1 ∨ w.2 = w.1.2.2)}
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  let q := DefMap.var (T := sourceAtoms) (X := A × Ends)
  have hh' : Definable sourceAtoms H' := (p.fst.test h.domain).inter
    (((p.fst.fst.pair p.snd).test hh).union
      ((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)))
  have hsub : H' ⊆ (Prod.fst ⁻¹' B) ×ˢ O := by
    rintro ⟨⟨a,x,y⟩,z⟩ ⟨⟨hab,hx,hy⟩,hm⟩
    refine ⟨hab,?_⟩
    rcases hm with h | h | h
    · exact hs a hab h
    · exact h.symm ▸ hx
    exact h.symm ▸ hy
  let M := {w : A × Ends | (w,w.2) ∈ Cone.mono (Lift V) H' (Geometry.axis i)}
  have he : rays V B O H i = Frechet.domain B O ∩ M := by
    refine Set.ext fun w => and_congr_right fun hw => ?_
    rw [ray_iff]
    change _ ↔ Surface.Runs (field V w.1)
      {z | (w ∈ Frechet.domain B O ∧ (z ∈ sliceAt H w.1 ∨ z=w.2.1 ∨ z=w.2.2)) ∧
        Geometry.axis i (V (w.1,z)) ≠ 0} w.2.1 w.2.2
    simp only [hw,true_and]
  rw [he]
  exact h.domain.inter ((q.pair q.snd).test (h.mono i H' hh' hsub))

theorem SmoothRules.arc (h : SmoothRules V B O) {H : Set (A × Plane)} (hh : Definable sourceAtoms H)
    (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (i : Bool) :
    DefMap sourceAtoms (rays V B O H i ×ˢ Frechet.I) (fun z => Frechet.arc V O i z.1 z.2) := by
  let K := {w : A × Plane | w.2 ∈ O}
  have hk : Definable sourceAtoms K := DefMap.var.snd.test h.phase
  let G := rays V B O H i ×ˢ Frechet.I
  let Z := ((A × Ends) × ℝ) × Plane
  have hG : Definable sourceAtoms G := def_prod (h.named_rays hh hs i) (def_interval DefMap.var)
  let p := DefMap.var (T := sourceAtoms) (X := Z)
  let x := p.fst.fst.snd.fst
  let y := p.fst.fst.snd.snd
  have hcoord := def_eq (def_axis p.snd i) (def_linear (def_axis x i) (def_axis y i) p.fst.snd)
  have hr := (p.fst.fst.fst.pair (x.pair p.snd)).test (h.named_rays hk (fun _ _ => Subset.rfl) i)
  have he : graphOn G (fun w => Frechet.arc V O i w.1 w.2) =
      {w : Z | w.1 ∈ G ∧ w.2 ∈ O ∧
        (w.2 = w.1.1.2.1 ∨ (w.1.1.1,w.1.1.2.1,w.2) ∈ rays V B O K i) ∧
        Geometry.axis i w.2 = linear (Geometry.axis i w.1.1.2.1) (Geometry.axis i w.1.1.2.2) w.1.2} := by
    apply Set.ext
    rintro ⟨⟨⟨a,x,y⟩,r⟩,z⟩
    refine and_congr_right fun ⟨⟨⟨ha,hx,hy⟩,hp⟩,ht⟩ => ?_
    rw [show Frechet.arc V O i (a,x,y) r = z ↔ _ from
      (ray_shape hp (h.regular a ha) hx hy (hs a ha)).2 r ht z]
    refine and_congr_right fun hz => and_congr (or_congr Iff.rfl ?_) Iff.rfl
    exact ⟨fun hh => ⟨⟨ha,hx,hz⟩,hh⟩,And.right⟩
  change DulacOmin.Definable sourceAtoms (DulacOmin.graphOn G _)
  rw [he]
  exact (p.fst.test hG).inter ((p.snd.test h.phase).inter (((def_eq p.snd x).union hr).inter hcoord))

theorem SmoothRules.trips (h : SmoothRules V B O) : Definable sourceAtoms (trips B O) := by
  let p := DefMap.var (T := sourceAtoms) (X := Trip A)
  exact (p.fst.test h.domain).inter (def_square p.snd.fst)

theorem SmoothRules.named_identity (h : SmoothRules V B O) :
    Named B O (fun _ _ x y s t => x = y ∧ s = t) := by
  let p := DefMap.var (T := sourceAtoms) (X := Trip A)
  exact ⟨fun hm => hm.2.le,
    h.trips.inter ((def_eq p.fst.snd.fst p.fst.snd.snd).inter (def_eq p.snd.fst.fst p.snd.fst.snd))⟩

variable {M : Gauge} {H : Set (A × Plane)} {γ : A → ℝ → Plane}

section Tests

variable (h : SmoothRules V B O) (hg : Reference B γ)
include h hg

theorem SmoothRules.named_arm (hh : Definable sourceAtoms H) (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (i : Bool) :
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
  have hl (w : Trip A) (hw : w ∈ D) : MapsTo (l w) Frechet.I Frechet.I :=
    fun _ ht => Icc_subset_Icc hw.2.1.1.1 hw.2.1.2.2 ((change_linear hw.2.2).maps ht)
  have hp : DefMap sourceAtoms (D ×ˢ Frechet.I) p := by
    have hm := u.fst.fst.fst.pair (def_linear u.fst.snd.fst.fst u.fst.snd.fst.snd u.snd)
    exact hg.named.comp (hm.restrict hI (subset_univ _))
      (fun w hw => ⟨hw.1.1.1.1,hl w.1 hw.1 hw.2⟩)
  have hq : DefMap sourceAtoms (D ×ˢ Frechet.I) q := by
    exact (h.arc hh hs i).comp ((u.fst.fst.pair u.snd).restrict hI (subset_univ _))
      (fun _ hw => ⟨hw.1.1,hw.2⟩)
  have hc (w) (hw : w ∈ D) : ContinuousOn (fun t => p (w,t)) Frechet.I :=
    (hg.cont _ hw.1.1.1).comp (change_linear hw.2.2).cont (hl w hw)
  have hk (w) (hw : w ∈ D) : ContinuousOn (fun t => q (w,t)) Frechet.I :=
    (ray_shape hw.1.2 (h.regular _ hw.1.1.1) hw.1.1.2.1 hw.1.1.2.2 (hs _ hw.1.1.1)).1
  have hd := M.measure hD hp hq hc hk
  let c := DefMap.var (T := sourceAtoms) (X := ℝ × ℝ)
  have ht := (hd.pair (z.snd.snd.restrict hD (subset_univ _))).preimage (c.fst.less c.snd)
  convert ht using 1
  apply Set.ext
  intro w
  constructor
  · rintro ⟨⟨hw,hb⟩,ha⟩
    have hi := (arm_regular (h.regular _ hw.1) hw.2.1 hw.2.2 (hs _ hw.1) ha.1).mp ha
    have hmem : w ∈ D := ⟨⟨hw,hi.1⟩,hb,ha.1⟩
    exact ⟨hmem,(distance_lt (M.continuous.comp_continuousOn (hc w hmem)) (M.continuous.comp_continuousOn (hk w hmem)) _).mpr hi.2⟩
  rintro ⟨hw,hd⟩
  have hn := (distance_lt (M.continuous.comp_continuousOn (hc w hw)) (M.continuous.comp_continuousOn (hk w hw)) _).mp hd
  exact ⟨⟨hw.1.1,hw.2.1⟩,(arm_regular (h.regular _ hw.1.1.1) hw.1.1.2.1 hw.1.1.2.2
    (hs _ hw.1.1.1) hw.2.2).mpr ⟨hw.1.2,hn⟩⟩

theorem SmoothRules.named_matching (hh : Definable sourceAtoms H) (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (n : ℕ) :
    Named B O (fun a ε => Matching M (γ a) (field V a) (sliceAt H a) ε n) := by
  induction n with
  | zero =>
    have hm := (h.named_arm (M := M) hg hh hs false).either (h.named_arm (M := M) hg hh hs true)
    simpa only [Matching,Bool.exists_bool] using hm
  | succ n ih =>
    exact ih.either (ih.compose ih hh hs)

theorem SmoothRules.named_word {bs : List (Itinerary.Block A)}
    (hb : ∀ b ∈ bs, b.Named sourceAtoms ∧ Contained B O b) (n : ℕ) :
    Named B O (fun a ε => Word M (γ a) (field V a) a n ε bs) := by
  induction bs with
  | nil => exact h.named_identity
  | cons b bs ih =>
    obtain ⟨hd,hs⟩ := hb b (by simp)
    have hp := h.named_matching (M := M) hg hd.inside (fun a ha _ hw => hs a ha (.inl (.inr hw))) n
    have hq := ih (fun k hk => hb k (List.mem_cons_of_mem _ hk))
    exact (hp.inlet hd.inlet).compose hq hd.outlet (fun a ha _ hw => hs a ha (.inr hw))

end Tests

variable {E : Set (A × Ends)} {bs : List (Block A)} {S : Set (A × Plane)} {n : ℕ}

theorem SmoothRules.passages (h : SmoothRules V B O) (hg : Reference B γ)
    (hE : Definable sourceAtoms E) (he : E ⊆ Prod.fst ⁻¹' B) (hn : bs ≠ [])
    (hk : ∀ b ∈ bs, b.Named sourceAtoms ∧ Contained B O b)
    (hd : ∀ b ∈ bs, SplitDepth V E b n) (hS : Definable sourceAtoms S) :
    Definable sourceAtoms (Frechet.passages M V γ E bs S) := by
  have hh := contained_stop hk hS
  exact named_passages hE he hn hd (fun b hm => (hh b hm).2) (h.named_word hg hh n)

theorem smooth_rules (hb : Definable sourceAtoms B) (ho : Definable sourceAtoms O)
    (hm : Recovery.MonotoneFamily sourceAtoms V) (hr : ∀ a, Regular (field V a)) :
    SmoothRules V B O :=
  ⟨hb,ho,fun a _ z _ => hr a z,fun i _ hU _ => hm DefMap.var.fst hU i⟩

end Speissegger.COne.Planar
