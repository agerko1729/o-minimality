module

public import PeriodLocalPeriods.Sections

@[expose] public section

/-!
# Scalar continuation on an arbitrary scheme base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ)
  {T : Type} [TopologicalSpace T] {ι : Type} (u : C(T,Point S)) (l : T → ι)

/-- Agreement of endpoint classes over a path in the actual
algebraic base. On a trivialized family this is ordinary
parallel transport. -/
def Follows {x y : T} (γ : Path x y) (c : betti p f (u x) k) (d : betti p f (u y) k) :=
  Travels p f k (γ.map u.continuous) c d

def Lifts := ∀ (x y : T) (γ : Path x y), (∀ i, l (γ i) = l x) →
  ∀ c : betti p f (u x) k, ∃ d, Follows p f k u γ c d

inductive Reached (x : T) (c : betti p f (u x) k) : (y : T) → betti p f (u y) k → Prop
  | start : Reached x c x c
  | step {y w : T} {d e} (h : Reached x c y d) (γ : Path y w)
    (ok : ∀ i, l (γ i) = l y) (travel : Follows p f k u γ d e) : Reached x c w e

variable {p f k} (L : Values p f k) (v : T → ℂ)

def Initial :=
  ∀ y : T, ∃ x : T, (∃ γ : Path x y, ∀ i, l (γ i) = l x) ∧
    ∃ c : betti p f (u x) k, ∀ w d, Reached p f k u l x c w d → L (u w) d = v w

def Continued :=
  ∀ x : T, ∃ c : betti p f (u x) k, ∀ (y : T) (γ : Path x y), (∀ i, l (γ i) = l x) →
    ∃ d, Follows p f k u γ c d ∧ L (u y) d = v y

theorem flat (c : ∀ x : T, betti p f (u x) k)
    (hc : ∀ (x y : T) (γ : Path x y), (∀ i, l (γ i) = l x) → Follows p f k u γ (c x) (c y))
    (he : ∀ x, L (u x) (c x) = v x) : Continued u l L v :=
  fun x => ⟨c x,fun y γ hγ => ⟨c y,hc x y γ hγ,he y⟩⟩

variable {u l L v}

theorem Initial.continued (H : Initial u l L v) (hl : Lifts p f k u l) : Continued u l L v := by
  intro x
  obtain ⟨w,⟨γ,hγ⟩,e,he⟩ := H x
  obtain ⟨c,hc⟩ := hl w x γ hγ e
  refine ⟨c,fun y δ hδ => ?_⟩
  obtain ⟨d,hd⟩ := hl x y δ hδ c
  exact ⟨d,hd,he y d ((Reached.start.step γ hγ hc).step δ hδ hd)⟩

theorem Continued.pull {R : Type} [TopologicalSpace R] (h : Continued u l L v) (g : C(R,T)) :
    Continued (u.comp g) (l ∘ g) L (v ∘ g) := by
  intro x
  obtain ⟨c,hc⟩ := h (g x)
  exact ⟨c,fun y γ hγ => hc (g y) (γ.map g.continuous) hγ⟩
end SharpPeriods.LocalPeriods
