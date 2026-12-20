module

public import PeriodPureGraded.Edge
public import PeriodPureDegeneration.Rows

@[expose] public section

/-! # Horizontal differential and homogeneous row cycles -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureGraded
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration

open PureForms
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (k n : ℕ)
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar

abbrev Row := ∀ i,DeRham.Omega K (S.R i) n

local instance rowGroup : AddCommGroup (Row S n) := inferInstance
local instance rowModule : Module ℂ (Row S n) := inferInstance

def place : Row S n →ₗ[ℂ] S.rel.E where
  toFun v i := Pi.single n (v i)
  map_add' v w := by
    funext i m
    by_cases e : m=n
    · subst m;rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_same]
    simp only [Pi.add_apply,Pi.single_eq_of_ne e,add_zero]
  map_smul' c w := by
    funext i m
    by_cases e : m=n
    · subst m;rw [Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,Pi.single_eq_same,Pi.single_eq_same];rfl
    simp only [Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero]

theorem read_place (v) : row S n (place S n v) = v := by
  funext i;exact Pi.single_eq_same n _

theorem high (v) : place S n v ∈ forms S n := by
  intro i m h
  exact Pi.single_eq_of_ne (by omega) _

def drow : Row S n →ₗ[ℂ] Row S n := (row S n).comp (S.block.h.comp (place S n))

theorem drow_eq (x : S.rel.E) : drow S n (row S n x) = row S n (S.block.h x) :=
  row_h S (read_place S n _)

def level : Submodule ℂ (Row S n) where
  carrier := {x | ∀i,n+G.level i ≠ k → x i=0}
  zero_mem' _ _ := rfl
  add_mem' a b i h := by rw [Pi.add_apply,a i h,b i h,add_zero]
  smul_mem' _ _ a i h := by rw [Pi.smul_apply,a i h,smul_zero]

def kernel := level S k n ⊓ (drow S n).ker
def image := (drow S n).range.comap (kernel S k n).subtype
local instance kernelAdd : AddCommGroup (kernel S k n) := (kernel S k n).addCommGroup
local instance kernelModule : Module ℂ (kernel S k n) := (kernel S k n).module
abbrev Horizontal := (kernel S k n) ⧸ image S k n

theorem closed_iff {x : S.rel.E} (hx : S.grade.part k x = x) (hf : x ∈ forms S n) :
    Closed (filtration S) k n x ↔ row S n x ∈ kernel S k n := by
  have h : row S n x ∈ level S k n := by
    intro i e
    change x i n = 0
    rw [←hx,Rings.part,ite_eq_right e]
  have eq := step_down S (differential S _ _ hf)
  rw [row_diff S hf,←drow_eq] at eq
  exact ⟨fun g => ⟨h,eq.mp g.next⟩,fun g => ⟨hx,hf,eq.mpr g.2⟩⟩

def send : cocycles (filtration S) k n →ₗ[ℂ] kernel S k n :=
  ((row S n).comp (cocycles (filtration S) k n).subtype).codRestrict _
    fun x => (closed_iff S k n (Closed.degree x.prop) (Closed.step x.prop)).mp x.prop

theorem homogeneous {x : Row S n} (h : x ∈ level S k n) : S.grade.part k (place S n x) = place S n x := by
  funext i m;rw [Rings.part]
  split
  · rfl
  change 0 = Pi.single n (x i) m
  by_cases e : m = n
  · subst m;rw [Pi.single_eq_same,h i ‹_›]
  rw [Pi.single_eq_of_ne e]

def includeRow (x : kernel S k n) : cocycles (filtration S) k n :=
  ⟨place S n x.val,(closed_iff S k n (homogeneous S k n x.prop.1) (high S n x.val)).mpr
    (by rw [read_place];exact x.prop)⟩

theorem send_onto : Surjective (send S k n) :=
  fun x => ⟨includeRow S k n x,Subtype.ext (read_place S n x.val)⟩

end SharpPeriods.PureGraded
