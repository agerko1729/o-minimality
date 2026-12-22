module

public import Speissegger.Frechet.Chains

@[expose] public section

/-! # A finite matching certificate for one continuous solution -/

noncomputable section
open Set Dulac Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Hilbert16.Assembly
set_option autoImplicit false
open Itinerary

variable {M : Gauge} {A : Type}

def Word (M : Gauge) (γ : ℝ → Plane) (X : Plane → Plane) (a : A) (n : ℕ) (ε : ℝ) :
    List (Block A) → Plane → Plane → ℝ → ℝ → Prop
  | [],x,y,s,t => x = y ∧ s = t
  | b::bs,x,y,s,t => ∃ w : Plane × ℝ, (a,w.1) ∈ b.outlet ∧
      ((a,x) ∈ b.inlet ∧ Matching M γ X (sliceAt b.inside a) ε n x w.1 s w.2) ∧
      Word M γ X a n ε bs w.1 y w.2 t

def TracksNear (M : Gauge) (γ : ℝ → Plane) (X : Plane → Plane) (a : A) (bs : List (Block A)) (ε : ℝ)
    (x y : Plane) (s t : ℝ) :=
  ∃ T η, Segment X univ η 0 T ∧ η 0 = x ∧ η T = y ∧ Tracks a η bs 0 T ∧
    Close M γ η s t 0 T ε

variable {γ η : ℝ → Plane} {X : Plane → Plane} {V : A × Plane → Plane} {E : Set (A × Ends)}
  {a : A} {bs : List (Block A)} {n : ℕ} {s t u v T ε : ℝ} {x y : Plane}

theorem Word.le (h : Word M γ X a n ε bs x y s t) : s ≤ t := by
  induction bs generalizing x s with
  | nil => exact h.2.le
  | cons b bs ih =>
    obtain ⟨w,_,⟨_,h⟩,k⟩ := h
    exact h.lt.le.trans (ih k)

theorem Word.lt (h : Word M γ X a n ε bs x y s t) (hne : bs ≠ []) : s < t := by
  cases bs with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    obtain ⟨w,_,⟨_,h⟩,k⟩ := h
    exact h.lt.trans_le k.le

theorem Word.realizes (h : Word M γ X a n ε bs x y s t) (hne : bs ≠ []) :
    TracksNear M γ X a bs ε x y s t := by
  induction bs generalizing x s with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    obtain ⟨⟨z,r⟩,h₁,⟨h₀,h⟩,k⟩ := h
    obtain ⟨u,η,hη,hx,hz,hn⟩ := h.segment
    by_cases hempty : bs = []
    · subst bs
      change z = y ∧ r = t at k
      rw [← k.2]
      exact ⟨u,η,⟨hη.lt,hη.deriv,hη.regular,fun _ _ => mem_univ _⟩,hx,hz.trans k.1,
        ⟨u,hη.lt,hx.symm ▸ h₀,hη.inside,hz.symm ▸ h₁,rfl⟩,hn⟩
    obtain ⟨v,ν,hν,hz',hy,ht,hk⟩ := ih k hempty
    obtain ⟨w,hw,hl,hr⟩ := Itinerary.paste hη hν (hz.trans hz'.symm)
    have wx : w 0 = x := (hl _ (left_mem_Icc.mpr hη.lt.le)).trans hx
    have wz : w u = z := (hl _ (right_mem_Icc.mpr hη.lt.le)).trans hz
    have wy : w (u+v) = y := (hr _ (right_mem_Icc.mpr hν.lt.le)).trans hy
    refine ⟨u+v,w,hw,wx,wy,⟨u,hη.lt,wx.symm ▸ h₀,?_,wz.symm ▸ h₁,?_⟩,
      join hn hk ⟨h.lt,k.lt hempty⟩ hl hr⟩
    · intro q hq
      rw [hl _ (Ioo_subset_Icc_self hq)]
      exact hη.inside q hq
    simpa only [add_zero] using ht.move u hr

theorem certify (h : Tracks a η bs u v) (hη : Segment (fun p => V (a,p)) univ η 0 T)
    (he : (a,η 0,η T) ∈ E) (hu : 0 ≤ u) (hv : v ≤ T)
    (hd : ∀ b ∈ bs, SplitDepth V E b n) (hne : bs ≠ []) (hst : s < t)
    (hn : Close M γ η s t u v ε) :
    Word M γ (fun p => V (a,p)) a n ε bs (η u) (η v) s t := by
  induction bs generalizing u s with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    obtain ⟨q,hq,hx,hi,hy,k⟩ := h
    have hc := hd b (by simp) a η T u q hη he hu hq (k.le.trans hv) hx hi hy
    have hg : Segment (fun p => V (a,p)) (sliceAt b.inside a) η u q :=
      ⟨hq,fun _ hz => hη.deriv _ (Icc_subset_Icc hu (k.le.trans hv) hz),
        fun _ hz => hη.regular _ (Icc_subset_Icc hu (k.le.trans hv) hz),hi⟩
    by_cases hempty : bs = []
    · subst bs
      change q = v at k
      subst q
      exact ⟨(η v,t),hy,⟨hx,hc.matching hg hst hn⟩,rfl,rfl⟩
    obtain ⟨r,hr,hl,hh⟩ := split_near hn hst ⟨hq,k.lt hempty⟩
    exact ⟨(η q,r),hy,⟨hx,hc.matching hg hr.1 hl⟩,
      ih k (hu.trans hq.le) (fun l hl => hd l (List.mem_cons_of_mem _ hl)) hempty hr.2 hh⟩

theorem word_iff (he : (a,x,y) ∈ E) (hd : ∀ b ∈ bs, SplitDepth V E b n)
    (hne : bs ≠ []) (hst : s < t) :
    Word M γ (fun p => V (a,p)) a n ε bs x y s t ↔
      TracksNear M γ (fun p => V (a,p)) a bs ε x y s t := by
  refine ⟨fun h => h.realizes hne,?_⟩
  rintro ⟨T,η,h,rfl,rfl,ht,hn⟩
  exact certify ht h he le_rfl le_rfl hd hne hst hn

end Speissegger.Frechet
