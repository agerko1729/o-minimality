module

public import PeriodPureCoordinates.Differential
public import PeriodPureBott.Diagram

@[expose] public section

/-! # Linear form coordinates for an absolute diagram and their compatibility with degree. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCoordinates
open Cech AlgebraicPairs FormalComparison.Pair
variable {m : ℕ}

open AlgebraicBundleDiagram AlgebraicBundleCech PureGraded
variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering m K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

variable {V : Face m → Type} [∀i,AddCommGroup (V i)] [∀i,Module ℂ (V i)]
  (P : PureBott.Diagram (Koszul.index (Fin m)) V)

structure Model where
  absolute : Absolute A
  coord : ∀S,E A n (chart S) ≃ₗ[ℂ] V S
  pass : ∀{S T} (h : S ≤ T) x,
    coord T (DeRham.pull (toChart A h) n x) = P.map h (coord S x)

namespace Model
variable {A n P} (X : Model A n P)

omit [Algebra ℂ K] [∀i,IsScalarTower ℂ K (A.ring i)] in
include X in
theorem void (i : Index m) (g : Schemes.relative i) : Subsingleton (E A n i) := by
  have := X.absolute i g
  exact Module.subsingleton (A.ring i) _

def map : Row (system A) n →ₗ[ℂ] PureBott.Space V :=
  LinearMap.pi fun S => (X.coord S).toLinearMap.comp (LinearMap.proj (chart S))

theorem at_map (v) (S) : X.map v S = X.coord S (v (chart S)) := rfl

theorem injective : Injective X.map := by
  intro x y h
  funext i
  rcases all (m:=m) i with ⟨S,rfl⟩|g
  · exact (X.coord S).injective (congrFun h S)
  exact (X.void i g).elim _ _

theorem onto : Surjective X.map := by
  intro v
  have ex (i) : ∃x : E A n i,∀S,∀h : i=chart S,X.coord S (h ▸ x) = v S := by
    rcases all (m:=m) i with ⟨S,rfl⟩|g
    · refine ⟨(X.coord S).symm (v S),fun T e => ?_⟩
      have he := charts e
      subst T
      exact (X.coord S).apply_symm_apply _
    exact ⟨0,fun S e => (unmarked S (e ▸ g)).elim⟩
  choose u hu using ex
  exact ⟨u,funext fun S => hu _ S rfl⟩

def iso := LinearEquiv.ofBijective X.map ⟨X.injective,X.onto⟩

theorem horizontal (v) : X.map (drow (system A) n v) = P.d (X.map v) := by
  funext T
  change X.coord T (drow (system A) n v (chart T)) = ∑S,(Koszul.index (Fin m)).sign T S • P.cartan.send T S (X.map v S)
  rw [expression,map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases g : S≤T
  · rw [dite_eq_left g,map_zsmul,X.pass,Cartan.Diagram.send,dite_eq_left
      (show (Koszul.index (Fin m)).below S T from g),at_map]
    rfl
  rw [dite_eq_right g,map_zero,Cartan.Diagram.send,dite_eq_right
    (show ¬(Koszul.index (Fin m)).below S T from g),AddMonoidHom.zero_apply,smul_zero]

theorem level (v) (k : ℕ) : v∈PureGraded.level (system A) k n ↔
    ∀S,n+((Koszul.index (Fin m)).degree S).val ≠ k → X.map v S = 0 := by
  have step (S) : (shape m).level (chart S) = ((Koszul.index (Fin m)).degree S).val := degree S
  constructor
  · intro h S g
    rw [at_map,h _ (by rwa [step]),map_zero]
  intro h i g
  rcases all (m:=m) i with ⟨S,rfl⟩|e
  · apply (X.coord S).injective
    rw [map_zero,←at_map]
    exact h S (by rwa [step] at g)
  exact (X.void i e).elim _ _
end Model
end SharpPeriods.PureCoordinates
