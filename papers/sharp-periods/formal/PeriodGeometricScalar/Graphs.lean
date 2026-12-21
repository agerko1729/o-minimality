module

public import PeriodGeometricScalar.Domain

@[expose] public section

/-!
# The expansion by a single scalar period on a semialgebraic domain
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}
variable [Smooth S.hom] {P : Pair S} (D : Image P) (W : Window S j)
  (a : Op.sections W.U D.M) (f : RealSpace (j+j) → ℂ) (R : Selection)

abbrev scalar (w : ℂ) := Grid.split (fun _ : Fin 1 => w)

/-- One algebraic section evaluated on transported classes. Only the
scalar values at endpoints in the window must agree. On a window
of lower dimension the ambient germs can differ. -/
def Single : Prop :=
  Branch P W.locus (D.sections (fun _ : Fin 1 => a)) (fun x _ => f x)

inductive Graph : ∀ n, Set (RealSpace n) → Prop where
  | scalar {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (h : R D)
      {j : ℕ} (W : Window S j) (a : Op.sections W.U D.M) (f : RealSpace (j+j) → ℂ)
      (branch : Single D W a f) : Graph _ (Cycles.mapGraph W.Y (scalar ∘ f))

def language : Assignment := fun n X F d => F = n ∧ d = 1 ∧ Graph R n X

theorem section_charted : D.Algebraic W.locus (D.sections (fun _ : Fin 1 => a)) := by
  refine ⟨{W.test},?_,?_⟩
  · simp [Window.locus]
  intro T h
  have : T = W.test := Finset.mem_singleton.mp h
  subst T
  exact ⟨_, fun _ _ _ => rfl⟩

theorem inclusion : Included (language R) (strata R) := by
  refine of_atoms fun _ _ _ _ h => ?_
  cases h.2.2 with
  | scalar D hD W a f hb =>
    have e : Included (strata R) (strata R) := fun _ _ hf => hf
    rw [← W.domain]
    exact e.atom ⟨rfl,rfl,.stratum D hD (section_charted D W a) hb⟩

/-- It suffices to admit scalar periods of flat cycles on cells. -/
def Reads (L : Assignment) : Prop :=
  ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P), R D →
    ∀ {j : ℕ} (W : Window S j), IsCell W.Y → ∀ (a : Op.sections W.U D.M)
      (b : ∀ z : W.locus, P.cycles z.val.2) (f : RealSpace (j+j) → ℂ), Flat P W.locus b →
      (∀ z : W.locus, D.period a z.val.2 (b z) = f z.val.1) → Def L (Cycles.mapGraph W.Y (scalar ∘ f))

theorem reads : Reads R (language R) := by
  intro S _ P D hD j W _ a b f hb hf
  have h : Single D W a f := D.flat W.locus _ _ hb fun z => funext fun _ => hf z
  have e : Included (language R) (language R) := fun _ _ ha => ha
  exact e.atom ⟨rfl,rfl,Graph.scalar D hD W a f h⟩

end SharpPeriods.GeometricScalar
