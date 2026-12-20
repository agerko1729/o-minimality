module

public import PeriodDiagramKatz.Automatic
public import PeriodWeylKatz.Bundle

@[expose] public section

/-!
# Geometric constructions from ordinary and projective diagrams
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

variable {K : Type} [Field K] {n : ℕ} {D : Calculus K (Fin n)}

/-- Add arbitrary smooth affine diagrams to the projective ones.
The standard linear operations are over the same function field. -/
inductive Origin : {V : Type} → [AddCommGroup V] → [Module K V] → Connection D V → Prop where
  | mixed {V : Type} [AddCommGroup V] [Module K V] {A : Connection D V} : Mixed.Origin A → Origin A
  | affine {J : Type} [Fintype J] {B : Cartan.Index J} {R : J → Type}
      [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)] (T : Spread.Family K B R) (c : Spread.Commuting D) :
      Coframe.Ordinary T → Origin (T.connection c)
  | subquotient {U V : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      {A : Connection D U} {B : Connection D V} : Gauss.Subquotient A B → Origin A → Origin B
  | sequence {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] {A : Connection D U} {B : Connection D V} {C : Connection D W} :
      Sequence A B C → Origin A → Origin C → Origin B
  | product {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] {A : Connection D U} {B : Connection D V} {C : Connection D W}
      (P : Pair A B C) : P.Generates → Origin A → Origin B → Origin C
  | pairing {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
      [AddCommGroup W] [Module K W] {A : Connection D U} {B : Connection D V} {C : Connection D W}
      (P : Pair A B C) : P.Separates → Origin A → Origin C → Origin B


variable [Algebra (FunctionField n) K] {d : ℕ} (F : Descent.Basis (FunctionField n) K d)
  (hD : Extends D Horizontal.Principal.ordinary)
  {V : Type} [AddCommGroup V] [Module K V] {A : Connection D V}

include F hD in
theorem Origin.global (ha : Origin A) : Mixed.Global A := by
  induction ha with
  | mixed h => exact h.global F hD
  | affine T c o => exact ordinary T F hD c o
  | subquotient T _ ih => exact Global.subquotient F hD T ih
  | sequence T _ _ ih ih' => exact Global.sequence F hD T ih ih'
  | product T ht _ _ ih ih' => exact Global.generated F hD T ht ih ih'
  | pairing T ht _ _ ih ih' => exact Global.separated F hD T ht ih ih'

include F hD in
theorem Origin.arithmetic {r : ℕ} (ha : Origin A) (E : Descent.Basis K V r) : A.Arithmetic E :=
  (ha.global F hD).arithmetic F hD E

open AlgebraicGeometry
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (G : AlgebraicBundle.Connection M)

def Geometric : Prop :=
  ∀ (C : AlgebraicBundle.Chart M) (s : C.Pieces), Origin (C.differential G s)

theorem Geometric.global (h : Geometric G) : WeylKatz.Bundle.Global G :=
  fun C s => (h C s).global (C.generic s).frame (C.generic s).extension_rule

theorem Geometric.frames (h : Geometric G) : AlgebraicBundle.DefinableFrames G :=
  (h.global G).frames G

end SharpPeriods.DiagramKatz
