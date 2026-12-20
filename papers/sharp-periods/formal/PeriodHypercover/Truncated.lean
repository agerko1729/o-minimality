module

public import PeriodSchemes
public import PeriodHypercover.Lifts

@[expose] public section

/-!
# Truncated augmented simplicial complex schemes
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

/-- The index counts vertices, so zero denotes the augmentation. -/
abbrev Arrow (m n : ℕ) := Fin m →o Fin n

structure Truncated (N : ℕ) where
  X : ℕ → Schemes.Space
  map : ∀ {m n}, m ≤ N → n ≤ N → Arrow m n → (X n ⟶ X m)
  id' : ∀ {n} (hn : n ≤ N), map hn hn OrderHom.id = 𝟙 _
  comp' : ∀ {l m n} (hl : l ≤ N) (hm : m ≤ N) (hn : n ≤ N)
    (f : Arrow l m) (g : Arrow m n), map hl hn (g.comp f) = map hm hn g ≫ map hl hm f

variable {N : ℕ}

structure Hom (D E : Truncated N) where
  app : ∀ n, n ≤ N → (D.X n ⟶ E.X n)
  natural : ∀ {m n} (hm : m ≤ N) (hn : n ≤ N) (f : Arrow m n),
    D.map hm hn f ≫ app m hm = app n hn ≫ E.map hm hn f

namespace Truncated

variable (D : Truncated N)

/-- All the faces of a simplex of size n with at most k vertices,
including the augmentation and the degenerate faces. -/
abbrev Tuple (k n : ℕ) := ∀ j : Fin (k+1), Arrow j.val n → Schemes.Point (D.X j.val)

abbrev entry {k n : ℕ} (x : D.Tuple k n) {j : ℕ} (hj : j ≤ k) (f : Arrow j n) :
    Schemes.Point (D.X j) := x ⟨j,Nat.lt_succ_of_le hj⟩ f

def Compatible {k n : ℕ} (hk : k ≤ N) (x : D.Tuple k n) : Prop :=
  ∀ {i j} (hi : i ≤ k) (hj : j ≤ k) (f : Arrow i j) (g : Arrow j n),
    D.entry x hi (g.comp f) = Schemes.along (D.map (hi.trans hk) (hj.trans hk) f) (D.entry x hj g)

abbrev Match {k : ℕ} (hk : k ≤ N) (n : ℕ) := {x : D.Tuple k n // D.Compatible hk x}

def faces {k n : ℕ} (hk : k ≤ N) (hn : n ≤ N) (p : Schemes.Point (D.X n)) : D.Match hk n :=
  ⟨fun i f => Schemes.along (D.map ((Nat.le_of_lt_succ i.isLt).trans hk) hn f) p,by
    intro i j hi hj f g
    dsimp only [entry]
    rw [D.comp' _ (hj.trans hk) hn,Schemes.along_comp]
    rfl⟩

theorem continuous_faces {k n : ℕ} (hk : k ≤ N) (hn : n ≤ N) :
    Continuous (D.faces hk hn) :=
  Continuous.subtype_mk (continuous_pi fun _ => continuous_pi fun _ => Schemes.continuous_along _) _

def Covers : Prop :=
  ∀ k (h : k+1 ≤ N), Lifts (D.faces ((Nat.le_succ k).trans h) h)

end Truncated

end SharpPeriods.Hypercover
