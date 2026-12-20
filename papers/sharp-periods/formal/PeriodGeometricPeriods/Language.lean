module

public import PeriodGeometricPeriods.Criteria
public import PeriodLocalPeriods.Intrinsic

@[expose] public section

/-!
# Period languages on smooth Gauss–Manin strata
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open AlgebraicBundle
open scoped Schemes
open SharpLN.LN SharpLN.Filtration Converse Boxes

/-- A choice of smooth realizations of the relative direct images.
This allows one fixed realization for each geometric family. -/
abbrev Selection := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S}, Image P → Prop

def graded : Selection := fun D => RegularSingular D.F ∧ D.Graded
def specialization (C : SpecializationCategory.Family) : Selection :=
  fun D => SpecializationCategory.Supported C D.F
def arithmetic : Selection := fun D => WeylKatz.Bundle.Global D.F

variable (R : Selection)

def Admissible := ∀ (S : Schemes.Space) [Smooth S.hom] (P : Pair S) (D : Image P), R D → D.Admissible

theorem polarized : Admissible graded := fun _ _ _ D h => D.graded h.1 h.2

theorem specialized {C : SpecializationCategory.Family} (h : SpecializationCategory.Operations C) :
    Admissible (specialization C) := fun _ _ _ D hf => D.specialization h hf

theorem globally_nilpotent : Admissible arithmetic := fun _ _ _ _ h => .inr h

/-- Periods on smooth strata of finite-type complex pairs.
The input specifies an algebraic section and a scalar branch
on a semialgebraic incidence. -/
inductive Graph : ∀ n, Set (RealSpace n) → Prop where
  | stratum {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (realizes : R D)
    {k v : ℕ} {U : Locus.Domain S k} {a : Reading P k v} {f : RealSpace k → Hodge.Vec v}
    (section_ : D.Algebraic U a) (branch : Branch P U a f) :
    Graph _ (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f))

def strata : Assignment := fun n X F d => F = n ∧ d = 1 ∧ Graph R n X

/-- The explicit projective generators and the period graphs
of the selected geometric strata, with real parameters. -/
def periods (K : ℕ → ℕ) := Templates.Together (Realized.Projective K) (strata R)

variable {R}

theorem inclusion (h : Admissible R) : Included (strata R) Leaves := by
  refine of_atoms fun _ _ _ _ t => ?_
  cases t.2.2 with
  | stratum D hD ha hb => exact D.graph (h _ _ _ hD) ha hb

theorem sharp (h : Admissible R) : ∃ B G, Common.Sharp (strata R) B G :=
  ((Common.in_box_iff _).mpr (inclusion h)).sharp

theorem scope (h : Admissible R) (K : ℕ → ℕ) : Common.Scope (periods R K) :=
  (Realized.scope_projective K).together ((Common.in_box_iff _).mpr (inclusion h))

theorem intermediate (h : Admissible R) {K : ℕ → ℕ} {L : Assignment}
    (hl : Included (Realized.Projective K) L) (hu : Included L (periods R K)) :
    LocalPeriods.LocalClass.Conclusion L :=
  LocalPeriods.LocalClass.conclusion ((Realized.scope_projective K).between (scope h K) hl hu)

theorem estimates (h : Admissible R) (K : ℕ → ℕ) : LocalPeriods.LocalClass.Conclusion (periods R K) :=
  LocalPeriods.LocalClass.conclusion (scope h K)

theorem mixed (K : ℕ → ℕ) : LocalPeriods.LocalClass.Conclusion (periods graded K) :=
  estimates polarized K

end SharpPeriods.GeometricPeriods
