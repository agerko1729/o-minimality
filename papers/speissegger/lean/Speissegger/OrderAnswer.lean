module

public import Speissegger.OrderQuestion
public import Speissegger.FamilyAnswer.Language
public import Speissegger.OrderedMarks.Plane
public import Speissegger.OrderedMarks.Sphere

/-! # Naming any finite number of ordered marks -/

@[expose] public section
noncomputable section
open Set DulacOmin
namespace Speissegger.OrderQuestion
open Question FamilyQuestion

set_option autoImplicit false

variable {A : Type}

theorem plane_graph (V : A × Plane → Plane) (W H : Set (A × Plane)) (m : ℕ) :
    records V W H univ m = OrderedMarks.returns V W H m := by
  ext w
  constructor
  · rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,_⟩,hx,hy,hz⟩
    exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi⟩,hx,hy,hz⟩
  rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi⟩,hx,hy,hz⟩
  exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,fun _ _ => mem_univ _⟩,hx,hy,hz⟩

theorem sphere_graph (V : A × Space → Space) (W H : Set (A × Space)) (m : ℕ) :
    records V W H sphere m = OrderedMarks.Spherical.returns V W H m := by
  ext w
  constructor
  · rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩
    exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩
  rintro ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩
  exact ⟨h₀,h₁,T,η,⟨ht,hd,hn,hi,hc⟩,hx,hy,hz⟩

theorem families {U : Set (ℝ → ℝ)} (hL : Interprets sourceAtoms (expanded U)) :
    OrderQuestion.Families (expanded U) := by
  intro A _ _ _
  constructor
  · intro V D hv hr W H hW hH _ hc hd m
    rw [OrderQuestion.plane_graph]
    exact names (OrderedMarks.planar hv.global hr (hW.definable hL) (hH.definable hL) hc hd m)
  intro V D hv hr W H hW hH hs hc hd m
  rw [OrderQuestion.sphere_graph]
  exact names (OrderedMarks.Spherical.spherical hv.global ⟨hr.1,hr.2.1,hr.2.2⟩
    (hW.definable hL) (hH.definable hL) hs hc hd m)

end Speissegger.OrderQuestion
