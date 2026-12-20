module

public import PeriodDeligneDiagram.Bridges

@[expose] public section

/-! # Totalization of a diagram of mixed Hodge complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneDiagram
open Deligne DeligneComplex AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {G : Diagram.Shape} {C D : Block G} (P : Partition C) (Q : Partition D)

variable {P Q} {T : Weights P} {S : Weights Q}

theorem Bridge.mixed (e : Bridge T S) (R : Reality S) (F : Forms P) {b : ℤ} {l : ℕ}
    (h : ∀i,Levels.Hypotheses ((e.pull R).node i) (F.node i) b l)
    (ht : (T.total.W l).v=⊤) (hs : (S.total.W l).v=⊤) (k : ℕ)
    (U : ℤ → Submodule ℂ (Q.grade.H k)) (d : Antitone U)
    (m : ∀ p,(F.total.on k p).map (e.total.total ht hs k).toLinearMap=U p) :
    F.total.Strict ∧ ((Levels.conjugation R.total hs k).flags U d).Mixed (S.total.onWeight k) (k+b) l :=
  ⟨((e.pull R).deligne F h).strict_total ht,e.total.mixed ht hs k ((e.pull R).deligne F h) U d m⟩

structure Claims : Prop where
  split : ∀ {G : Diagram.Shape} {C : Block G} {P : Partition C} (T : Weights P) (n : ℕ) (k : ℤ),
    Bijective (T.projections n k)
  lifts : ∀ {G : Diagram.Shape} {C D : Block G} {P : Partition C} {Q : Partition D}
    {T : Weights P} {S : Weights Q} {p : C.Morphism D} (e : Maps p T S),
      (∀i,(e i).Quasi) → e.filtered.Quasi
  comparison : ∀ {G : Diagram.Shape} {C D : Block G} {P : Partition C} {Q : Partition D}
    {T : Weights P} {S : Weights Q} (e : Bridge T S) (R : Reality S) (F : Forms P) {b : ℤ} {l : ℕ},
    (∀i,Levels.Hypotheses ((e.pull R).node i) (F.node i) b l) →
    ∀ (ht : (T.total.W l).v=⊤) (hs : (S.total.W l).v=⊤) (k : ℕ)
    (U : ℤ → Submodule ℂ (Q.grade.H k)) (d : Antitone U),
    (∀ p,(F.total.on k p).map (e.total.total ht hs k).toLinearMap=U p) →
      F.total.Strict ∧ ((Levels.conjugation R.total hs k).flags U d).Mixed (S.total.onWeight k) (k+b) l
  real : ∀ {G : Diagram.Shape} {C : Block G} {P : Partition C} {T : Weights P}
    {J : ∀i,Conjugation (C.X i).E}, Conjugates J T → Nonempty (Reality T)

theorem verified : Claims where
  split := Weights.bijective
  lifts := Maps.quasi
  comparison := Bridge.mixed
  real := fun h => ⟨h.reality⟩

end SharpPeriods.DeligneDiagram
