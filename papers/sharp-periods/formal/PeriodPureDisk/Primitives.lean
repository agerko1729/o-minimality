module

public import PeriodPureDisk.Simplices

@[expose] public section

/-! # Local primitives of singular cocycles by coning -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureDisk
open Filter Function Cycles.Chains Cycles.Transport PureCup PureSurface
variable {X : TopCat.{0}} {n : ℕ}

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def push (d : OpenPartialHomeomorph A B) (σ : Simp A n) : Simp B n :=
  if h : σ ∈ within d.source n then ⟨d ∘ σ,d.continuousOn.comp_continuous σ.continuous h⟩
  else ContinuousMap.const _ (d (σ (.single 0)))

theorem push_apply (d : OpenPartialHomeomorph A B) {σ : Simp A n} (h:σ∈within d.source n) (t : Delta n) :
    push d σ t = d (σ t) := by rw [push,dite_eq_left h];rfl

theorem push_within (d : OpenPartialHomeomorph A B) {σ : Simp A n} (h:σ∈within d.source n) :
    push d σ∈within d.target n := fun t => by rw [push_apply d h];exact d.map_source (h t)

theorem face_in {U:Set A} {σ:Simp A (n+1)} (h:σ∈within U (n+1)) (i:Fin (n+2)) :
    face σ i∈within U n := fun _ => h _

theorem push_face (d : OpenPartialHomeomorph A B) {σ : Simp A (n+1)} (h:σ∈within d.source (n+1))
    (i : Fin (n+2)) : face (push d σ) i=push d (face σ i) := by
  apply ContinuousMap.ext
  intro t
  rw [push_apply d (face_in h i)]
  exact push_apply d h _

def turn (c : Chart X) (a : ℂ) (σ : Simp X n) := push c (cone a (push c.symm σ))

variable {c:Chart X} {a:ℂ} (hc:Convex ℝ c.source) (ha:a∈c.source)
include hc ha in
theorem cone_in {σ:Simp X n} (h:σ∈within c.target n) :
    cone a (push c.symm σ)∈within c.source (n+1) := by
  intro z
  obtain ⟨t,w,rfl⟩ := join_surj z
  rw [cone_join,space_line]
  exact hc ha (push_within c.symm h w) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

include hc ha in
theorem turn_zero {σ:Simp X n} (h:σ∈within c.target n) : face (turn c a σ) 0=σ := by
  rw [turn,push_face c (cone_in hc ha h),face_zero]
  apply ContinuousMap.ext
  intro t
  rw [push_apply c (push_within c.symm h),push_apply c.symm h,c.right_inv (h t)]

include hc ha in
theorem turn_succ {σ:Simp X (n+1)} (h:σ∈within c.target (n+1)) (i:Fin (n+2)) :
    face (turn c a σ) i.succ=turn c a (face σ i) := by
  rw [turn,push_face c (cone_in hc ha h),face_succ,push_face c.symm h,turn]

theorem point (σ:Simp X 0) : ContinuousMap.const _ (atV σ 0)=σ :=
  ContinuousMap.ext (fun t => congrArg σ (Subsingleton.elim _ t))

include hc ha in
theorem primitive {f:Raw X 1} (h:∀σ∈within c.target 2,diff f σ=0) :
    ∃p : X→ℂ, Pulls f p c.target := by
  let p := fun x : X => f (turn c a (ContinuousMap.const (Delta 0) x))
  refine ⟨p,fun σ hσ => ?_⟩
  have t := h (turn c a σ) (push_within c (cone_in hc ha hσ))
  rw [three,turn_zero hc ha hσ] at t
  change f σ-f (face (turn c a σ) (0:Fin 2).succ)+f (face (turn c a σ) (1:Fin 2).succ)=0 at t
  rw [turn_succ hc ha hσ,turn_succ hc ha hσ] at t
  rw [change_diff,two]
  dsimp only [p]
  rw [point,point]
  linear_combination t

end SharpPeriods.PureDisk
