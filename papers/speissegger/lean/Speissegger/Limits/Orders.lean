module

public import Speissegger.Limits.Boundary

@[expose] public section

/-!
# Locating a cut in a definable total preorder

If one already knows the cut on a definable image,
either this decides the whole cut or an interval
spanning the cut avoids that image. Every threshold
in the interval gives the true cut along the image.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Limits

set_option autoImplicit false

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Set Atom}

structure OrderTest (L : Set Atom) (R : E → E → Prop) : Prop where
  named : Definable L {p : E × E | R p.1 p.2}
  trans : ∀ {x y z}, R x y → R y z → R x z
  total : ∀ x y, R x y ∨ R y x

def Lower (R : E → E → Prop) (C : Set E) := ∀ {x y}, R x y → y ∈ C → x ∈ C

variable {R : E → E → Prop} {C : Set E}

theorem OrderTest.test (h : OrderTest L R) {f g : F → E} (hf : DefMap L univ f) (hg : DefMap L univ g) :
    Definable L {x | R (f x) (g x)} := (hf.pair hg).test h.named

theorem OrderTest.pull (h : OrderTest L R) {f : F → E} (hf : DefMap L univ f) :
    OrderTest L (fun x y => R (f x) (f y)) := by
  let p := DefMap.var (T := L) (X := F × F)
  exact ⟨h.test (p.fst.map hf) (p.snd.map hf),fun h₁ h₂ => h.trans h₁ h₂,fun x y => h.total (f x) (f y)⟩

def gap (R : E → E → Prop) (l u : E) := {x | R l x ∧ R x u}

theorem OrderTest.gap_named (h : OrderTest L R) (l u : E) : Definable L (gap R l u) :=
  (h.test (DefMap.const l) DefMap.var).inter (h.test DefMap.var (DefMap.const u))

theorem OrderTest.gap_resolves (h : OrderTest L R) (hc : Lower R C) {l u : E} (hl : l ∈ C)
    (hu : u ∉ C) (hg : Definable L (C ∩ gap R l u)) : Definable L C := by
  have he : C = {x | R x l} ∪ (C ∩ gap R l u) := by
    ext x
    constructor
    · intro hx
      rcases h.total x l with hk | hk
      · exact .inl hk
      exact .inr ⟨hx,hk,(h.total x u).resolve_right fun h => hu (hc h hx)⟩
    rintro (h | h)
    · exact hc h hl
    exact h.1
  rw [he]
  exact (h.test DefMap.var (DefMap.const l)).union hg

theorem OrderTest.locate (h : OrderTest L R) (hc : Lower R C) (hn : ¬Definable L C)
    {f : F → E} (hf : DefMap L univ f) (ha : Definable L (f ⁻¹' C)) :
    ∃ l ∈ C, ∃ u ∉ C, ∀ y ∈ gap R l u, {x | R (f x) y} = f ⁻¹' C := by
  let p := DefMap.var (T := L) (X := E × F)
  let S := {z | ∃ x : F, f x ∈ C ∧ R z (f x)}
  let T := {z | ∃ x : F, f x ∉ C ∧ R (f x) z}
  have hs : Definable L S := ((p.snd.test ha).inter (h.test p.fst (p.snd.map hf))).ex
  have ht : Definable L T := ((p.snd.test ha.compl).inter (h.test (p.snd.map hf) p.fst)).ex
  have hlo : S ⊆ C := by rintro z ⟨x,hx,hz⟩; exact hc hz hx
  have hup : T ⊆ Cᶜ := by rintro z ⟨x,hx,hz⟩ hh; exact hx (hc hz hh)
  obtain ⟨l,hl,hl'⟩ : ∃ l ∈ C, l ∉ S := by
    apply Set.not_subset.mp
    intro hh
    exact hn (Subset.antisymm hlo hh ▸ hs)
  obtain ⟨u,hu,hu'⟩ : ∃ u ∈ Cᶜ, u ∉ T := by
    apply Set.not_subset.mp
    intro hh
    have hk : Definable L Cᶜ := Subset.antisymm hup hh ▸ ht
    exact hn (by simpa only [compl_compl] using hk.compl)
  refine ⟨l,hl,u,hu,fun y hy => ?_⟩
  ext x
  constructor
  · intro hh
    by_contra hx
    exact hu' ⟨x,hx,h.trans hh hy.2⟩
  intro hx
  have hh := (h.total (f x) l).resolve_right fun he => hl' ⟨x,hx,he⟩
  exact h.trans hh hy.1

theorem named_of_equiv {C : Set E} (e : A ≃L[ℝ] E) (h : Definable L (e ⁻¹' C)) : Definable L C := by
  have he : e.symm ⁻¹' (e ⁻¹' C) = C := by ext x; simp
  rw [← he]
  exact (linear_map e.symm).test h

end Speissegger.Limits
