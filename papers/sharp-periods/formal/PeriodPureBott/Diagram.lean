module

public import PeriodKoszul.Index
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Basic.Complex.Basic

@[expose] public section

/-! # Linear incidence complexes and homogeneous cohomology generators. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureBott
open Koszul

variable {J : Type} [Fintype J] (B : Cartan.Index J)
  (V : J → Type) [∀j,AddCommGroup (V j)] [∀j,Module ℂ (V j)]

structure Diagram where
  map : ∀{i j},B.below i j → V i →ₗ[ℂ] V j
  comp : ∀{i j k} (h : B.below i j) (g : B.below j k) x,
    map g (map h x) = map (B.trans i j k h g) x

abbrev Space (V : J → Type) := ∀j,V j
def At (n : ℕ) (x : Space V) := ∀j,(B.degree j).val ≠ n → x j = 0

namespace Diagram
variable {B V} (P : Diagram B V)

def cartan : Cartan.Diagram B V := ⟨fun h => (P.map h).toAddMonoidHom,P.comp⟩
def d : Space V →ₗ[ℂ] Space V where
  toFun := P.cartan.boundary
  map_add' := map_add _
  map_smul' c x := by
    funext j
    change (∑i,B.sign j i • P.cartan.send j i (c • x i)) =
      c • ∑i,B.sign j i • P.cartan.send j i (x i)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm c]
    unfold Cartan.Diagram.send
    split
    · rename_i h
      exact congrArg _ ((P.map h).map_smul c (x i))
    simp

theorem square (x : Space V) : P.d (P.d x) = 0 := P.cartan.square x

theorem next {n : ℕ} {x : Space V} (h : At B V n x) : At B V (n+1) (P.d x) := by
  intro j g
  change (∑i,B.sign j i • P.cartan.send j i (x i)) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases t : B.sign j i=0
  · rw [t,zero_smul]
  have e := (B.lower j i t).2
  rw [h i (by omega),map_zero,smul_zero]

def Acyclic := ∀x,P.d x=0 → ∃y,P.d y=x

structure Generator (n : ℕ) (z : Space V) : Prop where
  level : At B V n z
  closed : P.d z=0
  spans : ∀x,P.d x=0 → ∃(c:ℂ) (y:Space V),x=c • z + P.d y
  free : ∀(c:ℂ) (y:Space V),c • z = P.d y → c=0

variable {U : J → Type} [∀j,AddCommGroup (U j)] [∀j,Module ℂ (U j)]
    (Q : Diagram B U) (f : ∀j,V j →ₗ[ℂ] U j)

def line : Space V →ₗ[ℂ] Space U :=
  LinearMap.pi fun j => (f j).comp (LinearMap.proj j)

theorem commute (k : ∀ {i j} (h : B.below i j) x,f j (P.map h x) = Q.map h (f i x))
    (x : Space V) : line f (P.d x) = Q.d (line f x) := by
  funext j
  change f j (∑i,B.sign j i • P.cartan.send j i (x i)) =
    ∑i,B.sign j i • Q.cartan.send j i (f i (x i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  unfold Cartan.Diagram.send
  split
  · rename_i h
    exact congrArg _ (k h (x i))
  simp

omit [Fintype J] in
theorem line_inj (g : ∀j,Injective (f j)) : Injective (line f) :=
  fun _ _ e => funext fun j => g j (congrFun e j)

omit [Fintype J] in
theorem line_surj (g : ∀j,Surjective (f j)) : Surjective (line f) := fun x =>
  ⟨fun j => (g j (x j)).choose,funext fun j => (g j (x j)).choose_spec⟩
end Diagram
end SharpPeriods.PureBott
