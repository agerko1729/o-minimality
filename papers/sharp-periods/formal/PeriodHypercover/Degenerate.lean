module

public import PeriodHypercover.Matching
public import PeriodHypercover.Factor

@[expose] public section

/-!
# Extending a boundary over all maps missing a vertex
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry Schemes

open Schemes FiniteSpace

namespace Truncated.Boundary

variable {N k : ℕ} {D : Truncated N} {hk : k ≤ N} {A : Space}
  (F : D.Boundary hk (k+1) A)

variable {m n : ℕ}

def missing (hm : m ≤ N) (f : Arrow m (k+1)) (hf : ¬Surjective f) : A ⟶ D.X m :=
  let G := Factor.make f
  let hj := Nat.le_of_lt_succ (G.lt hf)
  F.get hj G.b ≫ D.map (m := m) hm (hj.trans hk) G.a

theorem missing_eq (hm : m ≤ N) (f : Arrow m (k+1)) (hf : ¬Surjective f)
    {j} (hj : j ≤ k) (a : Arrow m j) (b : Arrow j (k+1)) (hb : Function.Injective b)
    (e : b.comp a = f) :
    F.missing hm f hf = F.get hj b ≫ D.map hm (hj.trans hk) a := by
  let G := Factor.make f
  have hs := Nat.le_of_lt_succ (G.lt hf)
  obtain ⟨c,l,r⟩ := G.through a b hb e
  change F.get hs G.b ≫ D.map hm (hs.trans hk) G.a = _
  rw [← l,F.agree hs hj,Category.assoc,← D.comp',r]

theorem small {j} (hj : j ≤ k) (f : Arrow j (k+1)) : ¬Surjective f := by
  intro h
  have : k+1 ≤ j := by simpa using Fintype.card_le_of_surjective _ h
  omega

theorem missing_get (hm : m ≤ k) (f : Arrow m (k+1)) :
    F.missing (hm.trans hk) f (small hm f) = F.get hm f := by
  let G := Factor.make f
  have hs := G.le.trans hm
  change F.get hs G.b ≫ D.map _ _ G.a = _
  rw [← F.agree hm hs,G.eq']

theorem nononto {j} {f : Arrow m j} (hf : ¬Surjective f) (g : Arrow n m) :
    ¬Surjective (f.comp g) := fun h => hf (Surjective.of_comp h)

theorem missing_comp (hm : m ≤ N) (hn : n ≤ N)
    (f : Arrow m (k+1)) (hf : ¬Surjective f) (g : Arrow n m) :
    F.missing hn (f.comp g) (nononto hf g) = F.missing hm f hf ≫ D.map hn hm g := by
  let G := Factor.make f
  have hs := Nat.le_of_lt_succ (G.lt hf)
  have e : G.b.comp (G.a.comp g) = f.comp g := by rw [← OrderHom.comp_assoc,G.eq']
  rw [F.missing_eq hn _ _ hs _ _ G.one e,D.comp' hn hm,← Category.assoc]
  rfl

end Truncated.Boundary

end SharpPeriods.Hypercover
