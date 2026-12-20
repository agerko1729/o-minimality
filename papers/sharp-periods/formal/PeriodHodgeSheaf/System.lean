module

public import PeriodHodgeSheaf.Stalks

@[expose] public section

/-!
# Local sections determined by their values at a point
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Rule

variable {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
variable (A : Rule V)


/-- Local existence and uniqueness at the given point. -/
structure System : Prop where
  near : ∀ {x s}, s ∈ A.atPoint x → ∀ᶠ y in 𝓝 x, s ∈ A.atPoint y
  unique : ∀ {x s t}, s ∈ A.atPoint x → t ∈ A.atPoint x → s x = t x →
    ∀ᶠ y in 𝓝 x, s y = t y
  onto : ∀ x (v : V x), ∃ s ∈ A.atPoint x, s x = v

variable {A} (h : A.System) {x : X}

include h

theorem System.extend {s} (hs : s ∈ A.atPoint x) :
    ∃ U : Opens X, x ∈ U ∧ ∃ u : A.sections U, ∀ᶠ y in 𝓝 x, u.val y = s y := by
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp (h.near hs)
  exact ⟨⟨U, ho⟩, hx, ⟨cut ⟨U, ho⟩ s, A.cut_mem _ hu⟩, cut_near _ hx s⟩

theorem System.bijective (x : X) : Function.Bijective (A.evaluate x) := by
  constructor
  · intro v w e
    obtain ⟨U, hu, s, rfl⟩ := A.repr v
    obtain ⟨W, hw, t, rfl⟩ := A.repr w
    change A.value (A.germ hu s) = A.value (A.germ hw t) at e
    rw [A.value_germ, A.value_germ] at e
    exact (A.equal_germs hu hw s t).mpr (h.unique (s.property.1 _ hu) (t.property.1 _ hw) e)
  · intro v
    obtain ⟨s, hs, e⟩ := h.onto x v
    obtain ⟨U, hu, u, he⟩ := h.extend hs
    exact ⟨A.germ hu u, (A.value_germ hu u).trans (he.self_of_nhds.trans e)⟩

def System.fiber (x : X) : A.stalk x ≃ₗ[ℂ] V x :=
  LinearEquiv.ofBijective (A.evaluate x) (h.bijective x)

theorem System.at_germ {U : Opens X} (hx : x ∈ U) (s : A.sections U) :
    h.fiber x (A.germ hx s) = s.val x := A.value_germ hx s

end Rule

end SharpPeriods.HodgeSheaf
