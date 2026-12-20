module

public import PeriodMarkedMotion
public import PeriodRegularSections.Theorem
public import PeriodBettiModel

@[expose] public section

/-!
# Logarithmic extensions of constant Betti systems on a smooth scheme
-/

noncomputable section

namespace SharpPeriods.LogarithmicRows

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}


structure UnitOn (S : Schemes.Space) where
  f : C(Schemes.Point S,ℂ)
  regular : ∀ (U : Op S),∃ a : (Op.ring U)ˣ,∀ y,f (Op.point U y)=y (a:Op.ring U)

/-- The entries of a logarithmic period matrix are increments of
logarithms of regular units. No choice of a primitive is assumed. -/
structure Frame (P : Pair S) (m n : ℕ) where
  b : ∀ x,Module.Basis (Fin m ⊕ Fin n) ℂ (MixedComparison.V P x)
  u : Fin n → Fin m → UnitOn S
  left : ∀ {x y : Schemes.Point S} (γ : Path x y) j,forms P γ (b x (.inl j))=b y (.inl j)
  right : ∀ {x y : Schemes.Point S} (γ : Path x y) i,
    forms P γ (b x (.inr i))=b y (.inr i)-∑ j,PathCocycles.dlog (u i j).f γ.toContinuousMap • b y (.inl j)

namespace Frame
variable (A : Frame P m n)

abbrev v (i : Fin m ⊕ Fin n) : Sect P := fun x => A.b x i

theorem flat_left (j : Fin m) (x : Schemes.Point S) : A.v (.inl j)∈P.germs x :=
  ⟨univ,univ_mem,(BettiModel.flat _ _ P.stable _ _).mpr (fun γ _ => A.left γ j)⟩

def flat (l : Fin n → Fin m → Schemes.Point S → ℂ) (i : Fin n) : Sect P :=
  fun x => A.v (.inr i) x-∑ j,l i j x • A.v (.inl j) x

theorem corrected (l : Fin n → Fin m → Schemes.Point S → ℂ) {U : Set (Schemes.Point S)}
    (h : ∀ i j,ContinuousOn (l i j) U) (e : ∀ x∈U,∀ i j,Complex.exp (l i j x)=(A.u i j).f x) (i : Fin n) :
    P.space.Flat P.degree U (A.flat l i) := by
  refine (BettiModel.flat _ _ P.stable _ _).mpr ?_
  intro x y γ t
  have p (j) : PathCocycles.dlog (A.u i j).f γ.toContinuousMap=l i j y-l i j x := by
    let b : PathCocycles.Arc ℂ := ⟨l i j ∘ γ,(h i j).comp_continuous γ.continuous t⟩
    have a : PathCocycles.Logs ((A.u i j).f.comp γ.toContinuousMap) b := fun s => e _ (t s) i j
    exact a.increment_eq.trans (by simp [b])
  change forms P γ (A.flat l i x)=A.flat l i y
  simp only [flat,v,map_sub,A.right,map_sum,map_smul,A.left,p,sub_smul,Finset.sum_sub_distrib]
  abel

end Frame


end SharpPeriods.LogarithmicRows
