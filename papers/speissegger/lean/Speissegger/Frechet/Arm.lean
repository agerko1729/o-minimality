module

public import Speissegger.Frechet.Read
public import Speissegger.Frechet.Compare

@[expose] public section

/-! # Matching one coordinate-monotone arm to a subinterval -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin.Returns
namespace Speissegger.Frechet

def Arm (M : Gauge) (γ : ℝ → Plane) (X : Plane → Plane) (H : Set Plane) (i : Bool) (ε : ℝ)
    (x y : Plane) (s t : ℝ) :=
  s < t ∧ ∃ T η, Segment X H η 0 T ∧ Axis X i η 0 T ∧ η 0 = x ∧ η T = y ∧
    Close M γ η s t 0 T ε

variable {M : Gauge} {γ η : ℝ → Plane} {X : Plane → Plane} {H O : Set Plane} {i : Bool}
  {x y : Plane} {s t u v ε : ℝ}

theorem arm_of_segment (h : Segment X H η u v) (hi : Axis X i η u v)
    (hst : s < t) (hn : Close M γ η s t u v ε) :
    Arm M γ X H i ε (η u) (η v) s t := by
  let ν := fun r => η (r+u)
  refine ⟨hst,v-u,ν,Itinerary.shift h,?_,by simp [ν],by simp [ν],?_⟩
  · exact fun r hr => hi (r+u) ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hm := translate hn hst (-u) (ν := ν) (fun r _ => by
    change η (-u+r+u) = η r
    rw [show -u+r+u=r by ring])
  simpa only [neg_add_cancel,show -u+v=v-u by ring] using hm

theorem arm_iff (ha : AnalyticOnNhd ℝ X O) (hx : x ∈ O) (hy : y ∈ O) (hh : H ⊆ O)
    (hst : s < t) : Arm M γ X H i ε x y s t ↔
    Ray X H i x y ∧ Near (M.φ ∘ γ ∘ linear s t) (M.φ ∘ shape X O i x y) ε := by
  constructor
  · rintro ⟨_,T,η,h,hi,rfl,rfl,hn⟩
    obtain ⟨g,hg,he⟩ := hi.shape h ha (Recovery.segment_maps h hx hy hh)
    exact ⟨⟨T,η,h,hi,rfl,rfl⟩,((close_change (change_linear hst) hg).mpr hn).congr (fun _ hz => congrArg M.φ (he hz))⟩
  rintro ⟨⟨T,η,h,hi,rfl,rfl⟩,hn⟩
  obtain ⟨g,hg,he⟩ := hi.shape h ha (Recovery.segment_maps h hx hy hh)
  exact ⟨hst,T,η,h,hi,rfl,rfl,(close_change (change_linear hst) hg).mp (hn.congr (fun _ hz => congrArg M.φ (he hz).symm))⟩

end Speissegger.Frechet
