module

public import Speissegger.Frechet.Arm
public import Speissegger.Frechet.Split

@[expose] public section

/-! # Matching every physical subdivision in order -/

noncomputable section
open Set Dulac DulacOmin.Returns
namespace Speissegger.Frechet

def Matching (M : Gauge) (γ : ℝ → Plane) (X : Plane → Plane) (H : Set Plane) (ε : ℝ) :
    ℕ → Plane → Plane → ℝ → ℝ → Prop
  | 0,x,y,s,t => ∃ i, Arm M γ X H i ε x y s t
  | n+1,x,y,s,t => Matching M γ X H ε n x y s t ∨ ∃ w : Plane × ℝ, w.1 ∈ H ∧
      Matching M γ X H ε n x w.1 s w.2 ∧ Matching M γ X H ε n w.1 y w.2 t

variable {M : Gauge} {γ η : ℝ → Plane} {X : Plane → Plane} {H : Set Plane} {n : ℕ}
  {s t u v ε : ℝ} {x y : Plane}

theorem Matching.lt (h : Matching M γ X H ε n x y s t) : s < t := by
  induction n generalizing s t x y with
  | zero => obtain ⟨_,h⟩ := h; exact h.1
  | succ n ih =>
    rcases h with h | ⟨w,_,h,k⟩
    · exact ih h
    exact (ih h).trans (ih k)

theorem Matching.segment (h : Matching M γ X H ε n x y s t) :
    ∃ T η, Segment X H η 0 T ∧ η 0 = x ∧ η T = y ∧ Close M γ η s t 0 T ε := by
  induction n generalizing s t x y with
  | zero =>
    obtain ⟨i,_,T,η,h,_,hx,hy,hn⟩ := h
    exact ⟨T,η,h,hx,hy,hn⟩
  | succ n ih =>
    rcases h with h | ⟨⟨z,r⟩,hz,h,k⟩
    · exact ih h
    obtain ⟨u,η,hη,hx,he,hn⟩ := ih h
    obtain ⟨v,ν,hν,he',hy,hk⟩ := ih k
    have hg : Segment X univ ν 0 v := ⟨hν.lt,hν.deriv,hν.regular,fun _ _ => mem_univ _⟩
    obtain ⟨w,hw,hl,hr⟩ := Itinerary.paste hη hg (he.trans he'.symm)
    refine ⟨u+v,w,⟨hw.lt,hw.deriv,hw.regular,?_⟩,
      (hl _ (left_mem_Icc.mpr hη.lt.le)).trans hx,(hr _ (right_mem_Icc.mpr hν.lt.le)).trans hy,
      join hn hk ⟨h.lt,k.lt⟩ hl hr⟩
    intro q hq
    rcases lt_trichotomy q u with hh | hh | hh
    · rw [hl _ ⟨hq.1.le,hh.le⟩]
      exact hη.inside _ ⟨hq.1,hh⟩
    · rw [hh,hl _ (right_mem_Icc.mpr hη.lt.le),he]
      exact hz
    have hp : q-u ∈ Ioo 0 v := ⟨sub_pos.mpr hh,by linarith [hq.2]⟩
    have hq' := hr _ (Ioo_subset_Icc_self hp)
    rw [show u+(q-u) = q by ring] at hq'
    rw [hq']
    exact hν.inside _ hp

theorem Split.matching (h : Split X η n u v) (hv : Segment X H η u v)
    (hst : s < t) (hn : Close M γ η s t u v ε) :
    Matching M γ X H ε n (η u) (η v) s t := by
  induction n generalizing s t u v with
  | zero =>
    obtain ⟨i,hi⟩ := h
    exact ⟨i,arm_of_segment hv hi hst hn⟩
  | succ n ih =>
    rcases h with h | ⟨q,hq,h,k⟩
    · exact .inl (ih h hv hst hn)
    obtain ⟨r,hr,hl,hh⟩ := split_near hn hst hq
    exact .inr ⟨(η q,r),hv.inside _ hq,ih h (hv.restrict le_rfl hq.1 hq.2.le) hr.1 hl,
      ih k (hv.restrict hq.1.le hq.2 le_rfl) hr.2 hh⟩

end Speissegger.Frechet
