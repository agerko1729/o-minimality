module

public import PeriodHodgeCurves.Sheets

@[expose] public section

/-!
# Testing finite punctures and infinity on a meromorphic cover
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeCurves

open RationalEtale RationalFunctions HodgeCoordinates
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}
  {ι : Type} (p : Pt R → ι → ℂ)

def puncture (a b : V n) (w : Option ℂ) : ℂ → V n :=
  match w with
  | none => fun z => RationalFunctions.line a b z⁻¹
  | some u => fun z => RationalFunctions.line a b (z+u)

def missing (T : Table t) (a b : V n) (w : Option ℂ) :=
  slice T.H a b ≠ 0 ∧ ∀ u,w = some u → RationalFunctions.line a b u ∉ principal T.H

variable (T : Table t)

theorem boundary (f : V n → ℂ) : Boundary T.H f ↔
    ∀ a b w,missing T a b w → MeromorphicAt (f ∘ puncture a b w) 0 := by
  have h (a b : V n) (u : ℂ) : MeromorphicAt (f ∘ puncture a b (some u)) 0 ↔
      MeromorphicAt (f ∘ RationalFunctions.line a b) u := by
    change MeromorphicAt ((f ∘ RationalFunctions.line a b) ∘ fun x => x+u) 0 ↔ _
    rw [meromorphicAt_comp_add_const_iff_meromorphicAt,zero_add]
  constructor
  · intro v a b w hw
    cases w with
    | none => exact (v a b hw.1).2
    | some u => exact (h a b u).mpr ((v a b hw.1).1 u (hw.2 u rfl))
  intro v a b hab
  exact ⟨fun u hu => (h a b u).mp (v a b (some u) ⟨hab,fun _ e => Option.some.inj e ▸ hu⟩),
    v a b none ⟨hab,fun _ e => nomatch e⟩⟩

abbrev Atlas := ∀ a b w,missing T a b w → Sheets T (puncture a b w)

def Along (D : Atlas T) := ∀ a b w h i j k,
  MeromorphicAt (fun z => ratio p i j ((D a b w h).x z k)) 0

theorem tests (D : Atlas T) : Extends p T ↔ Along p T D := by
  constructor
  · intro u a b w h i j
    exact (sheets (D a b w h) _).mp (fun k => (boundary T _).mp (u i j k) a b w h)
  intro u i j k
  exact (boundary T _).mpr fun a b w h => (sheets (D a b w h) _).mpr (u a b w h i j) k

end SharpPeriods.HodgeCurves
