module

public import PeriodPureGraded
public import PeriodPureSpan

@[expose] public section

/-! # The Čech differential on a cover by two absolute charts -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwoRows
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule

variable {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering 2 K)
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)

abbrev Pair := Omega K (A.ring west) n × Omega K (A.ring east) n
abbrev Overlap := Omega K (A.ring joint) n

def diff (z : Pair A n) : Overlap A n := pull (v A) n z.2 - pull (u A) n z.1

def pair : Row (S A) n →ₗ[ℂ] Pair A n := (LinearMap.proj west).prod (LinearMap.proj east)
def meet : Row (S A) n →ₗ[ℂ] Overlap A n := LinearMap.proj joint

def pack (z : Pair A n) (t : Overlap A n) : Row (S A) n :=
  Pi.single west z.1 + Pi.single east z.2 + Pi.single joint t

@[simp] theorem first (z t) : pair A n (pack A n z t) = z := by
  change ((pack A n z t) west,(pack A n z t) east) = z
  simp [pack,we,we.symm,wj,ej]

@[simp] theorem last (z t) : meet A n (pack A n z t) = t := by
  change (pack A n z t) joint = t
  simp [pack,wj.symm,ej.symm]

theorem ext_row (h : Absolute A) {x y : Row (S A) n}
    (a : pair A n x = pair A n y) (b : meet A n x = meet A n y) : x = y := by
  funext i
  rcases indices i with rfl|rfl|rfl|e
  · exact congrArg Prod.fst a
  · exact congrArg Prod.snd a
  · exact b
  exact (empty A h e n).elim _ _

theorem start (x) : pair A n (drow (S A) n x) = 0 := by
  let z := place (S A) n x
  change ((S A).block.h z west n,(S A).block.h z east n) = 0
  rw [level_zero A _ _ degree_w,level_zero A _ _ degree_e];rfl

theorem finish (x) : meet A n (drow (S A) n x) = diff A n (pair A n x) := by
  let z := place (S A) n x
  change (S A).block.h z joint n = _
  rw [horizontal]
  change diff A n (pair A n (row (S A) n z)) = _
  rw [read_place]

theorem low (h : Absolute A) (x) : x ∈ kernel (S A) n n ↔
    meet A n x = 0 ∧ diff A n (pair A n x) = 0 := by
  constructor
  · intro e
    exact ⟨e.1 joint (by simp),by rw [←finish,show drow (S A) n x = 0 from e.2,map_zero]⟩
  rintro ⟨b,a⟩
  refine ⟨?_,ext_row A n h (by rw [start,map_zero]) (by rw [finish,a,map_zero])⟩
  intro i t
  rcases indices i with rfl|rfl|rfl|e
  · simp at t
  · simp at t
  · exact b
  exact (empty A h e n).elim _ _

theorem high (h : Absolute A) (x) : x ∈ kernel (S A) (n+1) n ↔ pair A n x = 0 := by
  constructor
  · intro e
    exact Prod.ext (e.1 west (by simp)) (e.1 east (by simp))
  intro a
  refine ⟨?_,ext_row A n h (by rw [start,map_zero]) (by rw [finish,a,map_zero];simp [diff])⟩
  intro i t
  rcases indices i with rfl|rfl|rfl|e
  · exact congrArg Prod.fst a
  · exact congrArg Prod.snd a
  · simp at t
  exact (empty A h e n).elim _ _

end SharpPeriods.PureTwoRows
