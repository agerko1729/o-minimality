module

public import PeriodDiagramKatz.Origin

@[expose] public section

/-!
# Gauss–Manin systems of ordinary smooth diagrams have definable horizontal branches
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.DiagramKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Mixed

open AlgebraicChart
attribute [local instance] Coframe.termsModule

variable {n a r : ℕ} {A : Affine n a} (S : Point.Component A)
  {J : Type} [Fintype J] {B : Cartan.Index J}
  {V : J → Type} [∀ j, CommRing (V j)] [∀ j, Algebra ℂ (V j)] [∀ j, Algebra S.K (V j)]
  [∀ j, IsScalarTower ℂ S.K (V j)] {T : Spread.Family S.K B V} (o : Coframe.Ordinary T)
  (P : Point.Equation A r)

include o in
/-- The reduction consists of Kähler cocycles and exactness identities.
No additional hypothesis on the origin of the diagram is necessary. -/
theorem unrestricted (hA : General.Semialgebraic A)
    (X : Coframe.Reduction (K := ℂ) (Coframe.algebraic T) (Coframe.parameter S).x (P.atPoint S)) :
    GraphsOn A P.localMatrix 1 := by
  let : CharZero S.K := charZero_of_injective_algebraMap (algebraMap ℂ S.K).injective
  let Q := Coframe.parameter S
  let U := (o.connecting Q).sections X
  have hg := Global.subquotient S.frame S.extension_rule U.subquotient.some
    (connecting S.frame o Q S.extension_rule)
  exact General.Admissible.unrestricted ⟨hA,P.intrinsic S _ _ U.matrix
    (hg.arithmetic S.frame S.extension_rule _)⟩

open AlgebraicGeometry
open scoped AlgebraicGeometry Schemes

structure Claims : Prop where
  diagram : ∀ (n d : ℕ) (K : Type) [Field K] [Algebra (FunctionField n) K]
    (_ : Descent.Basis (FunctionField n) K d) (D : Calculus K (Fin n))
    (_ : Extends D Horizontal.Principal.ordinary) (c : Spread.Commuting D)
    (J : Type) [Fintype J] (B : Cartan.Index J) (R : J → Type) [∀ j, CommRing (R j)]
    [∀ j, Algebra K (R j)] (T : Spread.Family K B R),
    Coframe.Ordinary T → Global (T.connection c)
  closure : ∀ (n d r : ℕ) (K M : Type) [Field K] [Algebra (FunctionField n) K]
    [AddCommGroup M] [Module K M] (D : Calculus K (Fin n)) (A : Connection D M)
    (_ : Descent.Basis (FunctionField n) K d) (_ : Extends D Horizontal.Principal.ordinary)
    (E : Descent.Basis K M r), Origin A → A.Arithmetic E
  branches : ∀ (n a r : ℕ) (A : Affine n a) (S : Point.Component A)
    (J : Type) [Fintype J] (B : Cartan.Index J)
    (V : J → Type) [∀ j, CommRing (V j)] [∀ j, Algebra ℂ (V j)] [∀ j, Algebra S.K (V j)]
    [∀ j, IsScalarTower ℂ S.K (V j)] (T : Spread.Family S.K B V) (_ : Coframe.Ordinary T)
    (P : Point.Equation A r), General.Semialgebraic A →
    Coframe.Reduction (K := ℂ) (Coframe.algebraic T) (Coframe.parameter S).x (P.atPoint S) →
    GraphsOn A P.localMatrix 1
  scheme : ∀ {X : Schemes.Space} {M : X.left.Modules} [Smooth X.hom]
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (F : AlgebraicBundle.Connection M),
    Geometric F → AlgebraicBundle.DefinableFrames F

theorem verified : Claims where
  diagram _ _ _ _ _ F _ h c _ _ _ _ _ _ T o := ordinary T F h c o
  closure _ _ _ _ _ _ _ _ _ _ _ F h E ho := ho.arithmetic F h E
  branches _ _ _ _ S _ _ _ _ _ _ _ _ _ o P := unrestricted S o P
  scheme := Geometric.frames

end SharpPeriods.DiagramKatz
