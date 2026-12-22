module

public import Speissegger.Recovery.Universal

@[expose] public section

/-!
# Uniform witnesses, with connectedness required only for completeness

A witness always gives an actual trajectory. The converse is
uniform in all parameters for which the section is preconnected.
There is no need to test this property in the defining formula.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin DulacOmin.Returns

namespace Speissegger.Recovery

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane} {H W : Set (A × Plane)}

def witnessed (V : A × Plane → Plane) (H : Set (A × Plane)) (k : ℕ) : Set ((A × Ends) × Plane) :=
  {w | ((w.2 = w.1.2.1 ∨ w.2 = w.1.2.2) ∧ w.1 ∈ chains V H k) ∨ w ∈ joints V H k}

theorem witnessed_sound {a : A} {x y z : Plane} {k : ℕ} (h : ((a,x,y),z) ∈ witnessed V H k) :
    Marked (fun w => V (a,w)) (sliceAt H a) x y z := by
  rcases h with ⟨h | h,hk⟩ | ⟨hz,h,k⟩
  · change z = x at h
    rw [h]
    exact (Chain.travel hk).first
  · change z = y at h
    rw [h]
    exact (Chain.travel hk).last
  exact (Chain.travel h).paste (Chain.travel k) hz

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {L : Set Atom}

theorem witnessed_definable (hm : MonotoneFamily L V) (hh : Definable L H) (n : ℕ) :
    Definable L (witnessed V H n) := by
  have hk := global_chains hm hh n
  let p := DefMap.var (T := L) (X := (A × Ends) × Plane)
  exact (((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)).inter
    (p.fst.test hk)).union (joints_definable hh hk)

theorem witnessed_complete (hb : PlanarBound L) (hv : DefMap L univ V)
    (ha : ∀ a, AnalyticOnNhd ℝ (fun z => V (a,z)) univ) (hw : Definable L W) :
    ∃ k, ∀ (H : Set (A × Plane)) (a : A) (x y z : Plane),
      IsPreconnected (sliceAt W a) → Disjoint (sliceAt H a) (sliceAt W a) →
      (a,x) ∈ W → (a,y) ∈ W →
      Marked (fun w => V (a,w)) (sliceAt H a) x y z → ((a,x,y),z) ∈ witnessed V H k := by
  obtain ⟨k,hk⟩ := depth_of_crossings hb ha hv hw
  refine ⟨k,fun H a x y z hc hd hx hy hm => ?_⟩
  have hX (z) := ha a z (mem_univ _)
  have hdepth γ t (h : Segment (fun w => V (a,w)) (sliceAt H a) γ 0 t)
      (h₀ : γ 0 = x) (h₁ : γ t = y) : Bounded (fun w => V (a,w)) (sliceAt H a) γ t k := by
    have h₀' : γ 0 ∈ sliceAt W a := h₀.symm ▸ hx
    have h₁' : γ t ∈ sliceAt W a := h₁.symm ▸ hy
    exact hk a _ hd γ t h (h.inj_open hX h₀' hd)
      (fun _ ht hs _ => h.single hX hc h₀' h₁' hd ht hs)
  exact (marked_iff hdepth).mp hm

theorem planar_bound : PlanarBound sourceAtoms := by
  intro X _ _ _ F hF
  exact family_bound source_tests hF

end Speissegger.Recovery
