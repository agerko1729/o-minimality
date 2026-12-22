module

public import Speissegger.Recovery.SphereSegment

@[expose] public section

/-! # The values of a field off the sphere do not affect its passages -/

noncomputable section
open Set
namespace Speissegger.Sphere

variable {X Y : Space → Space} {H : Set Space} {γ : ℝ → Space} {s t : ℝ}
  {x y z : Space}

theorem Segment.agree (h : Segment X H γ s t) (he : EqOn X Y globe) : Segment Y H γ s t where
  lt := h.lt
  deriv r hr := (h.deriv r hr).congr_deriv (he (h.surface hr))
  regular r hr := (he (h.surface hr)) ▸ h.regular r hr
  inside := h.inside
  surface := h.surface

theorem Marked.agree (h : Marked X H x y z) (he : EqOn X Y globe) : Marked Y H x y z := by
  obtain ⟨t,γ,h,hx,hy,hz⟩ := h
  exact ⟨t,γ,h.agree he,hx,hy,hz⟩

theorem Tangent.agree (h : Tangent X) (he : EqOn X Y globe) : Tangent Y := by
  intro x hx
  rw [← he hx]
  exact h x hx

theorem marks_agree {A : Type} {V V' : A × Space → Space} {W H : Set (A × Space)}
    (h : ∀ a : A, EqOn (fun z => V (a,z)) (fun z => V' (a,z)) globe) :
    markedReturns V W H = markedReturns V' W H := by
  ext w
  exact ⟨fun ⟨hx,hy,hm⟩ => ⟨hx,hy,hm.agree (h _)⟩,
    fun ⟨hx,hy,hm⟩ => ⟨hx,hy,hm.agree (h _).symm⟩⟩

end Speissegger.Sphere
