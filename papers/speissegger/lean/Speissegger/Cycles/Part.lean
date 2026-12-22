module

public import Speissegger.Cycles.Depth

@[expose] public section

/-! # Matching an initial arc of a specified first return -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {M : Gauge} {X : Plane → Plane} {D : Set Plane} {x y z : Plane}
  {γ η : ℝ → Plane} {T s t e : ℝ} {n : ℕ}

def Part (M : Gauge) (γ : ℝ → Plane) (X : Plane → Plane) (D : Set Plane)
    (x y z : Plane) (e : ℝ) :=
  ∃ T η, Segment X D η 0 T ∧ η 0 = x ∧ η T = y ∧
    ∃ q ∈ Ioc 0 T, η q = z ∧ Close M γ η 0 1 0 q e

theorem open_match (h : Segment X D η s t) (hs : Split X η n s t)
    (hc : ContinuousOn γ I) (M : Gauge) : ∃ e, Matching M γ X D e n (η s) (η t) 0 1 := by
  have hv : ContinuousOn η (Icc s t) := fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt
  have hl : Change id 0 1 0 1 := ⟨zero_lt_one,continuousOn_id,fun _ _ _ _ h => h,rfl,rfl⟩
  have hr := change_linear h.lt
  have hh := (distance_lt (M.continuous.comp_continuousOn hc)
    (M.continuous.comp_continuousOn (hv.comp hr.cont hr.maps)) _).mp (lt_add_one _)
  exact ⟨_,hs.matching h zero_lt_one ((close_change hl hr).mp hh)⟩

theorem part_iff (hc : ContinuousOn γ I)
    (hd : ∀ T η, Segment X D η 0 T → η 0 = x → η T = y → Split X η n 0 T) :
    Part M γ X D x y z e ↔ Matching M γ X D e n x z 0 1 ∧
      (z = y ∨ z ∈ D ∧ ∃ r, Matching M γ X D r n z y 0 1) := by
  constructor
  · rintro ⟨T,η,h,hx,hy,q,hq,hz,hn⟩
    have hs := hd T η h hx hy
    have ht := (hs.restrict le_rfl hq.2).matching (h.restrict le_rfl hq.1 hq.2) zero_lt_one hn
    rw [hx,hz] at ht
    refine ⟨ht,?_⟩
    rcases hq.2.eq_or_lt with rfl | hlt
    · exact .inl (hz.symm.trans hy)
    obtain ⟨r,hr⟩ := open_match (h.restrict hq.1.le hlt le_rfl) (hs.restrict hq.1.le le_rfl) hc M
    rw [hz,hy] at hr
    exact .inr ⟨hz ▸ h.inside _ ⟨hq.1,hlt⟩,r,hr⟩
  rintro ⟨h,k⟩
  obtain ⟨s,η,hη,hx,hz,hc⟩ := h.segment
  rcases k with he | ⟨hmem,r,hk⟩
  · exact ⟨s,η,hη,hx,hz.trans he,s,⟨hη.lt,le_rfl⟩,hz,hc⟩
  obtain ⟨t,ν,hν,hz',hy,_⟩ := hk.segment
  have hU : Segment X univ ν 0 t := ⟨hν.lt,hν.deriv,hν.regular,fun _ _ => mem_univ _⟩
  obtain ⟨w,hw,hl,hr⟩ := Itinerary.paste hη hU (hz.trans hz'.symm)
  have h₀ := (hl _ (left_mem_Icc.mpr hη.lt.le)).trans hx
  have h₁ := (hl _ (right_mem_Icc.mpr hη.lt.le)).trans hz
  have h₂ := (hr _ (right_mem_Icc.mpr hν.lt.le)).trans hy
  have hn := translate hc zero_lt_one 0 (ν := w) (by simpa only [zero_add] using hl)
  simp only [zero_add] at hn
  refine ⟨s+t,w,⟨hw.lt,hw.deriv,hw.regular,?_⟩,h₀,h₂,s,⟨hη.lt,le_add_of_nonneg_right hν.lt.le⟩,h₁,hn⟩
  intro q hq
  rcases lt_trichotomy q s with hh | hh | hh
  · rw [hl _ ⟨hq.1.le,hh.le⟩]
    exact hη.inside _ ⟨hq.1,hh⟩
  · rwa [hh,h₁]
  have hp : q-s ∈ Ioo 0 t := ⟨sub_pos.mpr hh,by linarith [hq.2]⟩
  have hq' := hr _ (Ioo_subset_Icc_self hp)
  rw [show s+(q-s)=q by ring] at hq'
  rw [hq']
  exact hν.inside _ hp

theorem part_whole (hy : y ∉ D) :
    Part M γ X D x y y e ↔ ∃ T η, Segment X D η 0 T ∧ η 0 = x ∧ η T = y ∧ Close M γ η 0 1 0 T e := by
  constructor
  · rintro ⟨T,η,h,hx,hy',q,hq,hz,hn⟩
    rcases hq.2.eq_or_lt with rfl | ht
    · exact ⟨_,η,h,hx,hy',hn⟩
    exact (hy (hz ▸ h.inside _ ⟨hq.1,ht⟩)).elim
  rintro ⟨T,η,h,hx,hy,hn⟩
  exact ⟨T,η,h,hx,hy,T,⟨h.lt,le_rfl⟩,hy,hn⟩

variable {A : Type} {V : A × Plane → Plane} {B : Set A} {O : Set Plane}
  {H W : Set (A × Plane)} {g : A → ℝ → Plane}

abbrev Stops (A : Type) := ((A × Ends) × Plane) × ℝ

def initial (M : Gauge) (V : A × Plane → Plane) (g : A → ℝ → Plane) (W H : Set (A × Plane)) :
    Set (Stops A) :=
  {w | let a := w.1.1.1
       let x := w.1.1.2.1
       let y := w.1.1.2.2
       (a,x) ∈ W ∧ (a,y) ∈ W ∧ Part M (g a) (field V a) (sliceAt H a) x y w.1.2 w.2}

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem Access.initial (h : Access V B O) (M : Gauge) (hg : Reference B g)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : W ⊆ B ×ˢ O) (ht : ∀ a ∈ B, sliceAt H a ⊆ O)
    (hc : ∀ a ∈ B, IsPreconnected (sliceAt W a)) (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a)) :
    Definable sourceAtoms (initial M V g W H) := by
  obtain ⟨n,hn⟩ := h.bounds W hw
  have hm := named_matched M h.rules hg hh ht n
  let p := DefMap.var (T := sourceAtoms) (X := Stops A)
  let a := p.fst.fst.fst
  let x := p.fst.fst.snd.fst
  let y := p.fst.fst.snd.snd
  let z := p.fst.snd
  have hp := ((a.pair (x.pair z)).pair p.snd).test hm
  have hq := (a.pair (z.pair y)).test hm.ex
  have htail := (def_eq z y).union (((a.pair z).test hh).inter hq)
  convert ((a.pair x).test hw).inter (((a.pair y).test hw).inter (hp.inter htail)) using 1
  refine Set.ext fun ⟨⟨⟨a,x,y⟩,z⟩,e⟩ => and_congr_right fun hx => and_congr_right fun hy => ?_
  have ha := (hs hx).1
  have hfull := hn a ha (hc a ha) (fun _ hx => (hs hx).2) _ (ht a ha) (hd a ha)
  rw [part_iff (hg.cont a ha) (fun T η h h₀ h₁ => hfull η T h (h₀.symm ▸ hx) (h₁.symm ▸ hy))]
  constructor
  · rintro ⟨hp,he | ⟨hz,r,hr⟩⟩
    · exact ⟨⟨⟨ha,(hs hx).2,he.symm ▸ (hs hy).2⟩,hp⟩,.inl he⟩
    exact ⟨⟨⟨ha,(hs hx).2,ht a ha hz⟩,hp⟩,.inr ⟨hz,r,⟨ha,ht a ha hz,(hs hy).2⟩,hr⟩⟩
  rintro ⟨hp,he | ⟨hz,r,_,hr⟩⟩
  · exact ⟨hp.2,.inl he⟩
  exact ⟨hp.2,.inr ⟨hz,r,hr⟩⟩

end Speissegger.Cycles
