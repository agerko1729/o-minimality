module

public import PeriodPureGerms
public import PeriodAlgebraicBundleThom.Slit

@[expose] public section

/-! # Primitives on star-convex coordinate neighborhoods -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMeridian
open PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {n:ℕ}
variable {c:Chart X} {a:ℂ} (hc:StarConvex ℝ a c.source)
include hc in
theorem cone_in {σ:Simp X n} (h:σ∈within c.target n) :
    cone a (push c.symm σ)∈within c.source (n+1) := by
  intro z
  obtain ⟨t,w,rfl⟩ := join_surj z
  rw [cone_join,space_line]
  exact hc (push_within c.symm h w) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)

include hc in
theorem turn_zero {σ:Simp X n} (h:σ∈within c.target n) : face (turn c a σ) 0=σ := by
  rw [turn,push_face c (cone_in hc h),face_zero]
  apply ContinuousMap.ext
  intro t
  rw [push_apply c (push_within c.symm h),push_apply c.symm h,c.right_inv (h t)]

include hc in
theorem turn_succ {σ:Simp X (n+1)} (h:σ∈within c.target (n+1)) (i:Fin (n+2)) :
    face (turn c a σ) i.succ=turn c a (face σ i) := by
  rw [turn,push_face c (cone_in hc h),face_succ,push_face c.symm h,turn]

include hc in
theorem primitive {f:Raw X 1} (h:∀σ∈within c.target 2,diff f σ=0) :
    ∃p : X→ℂ, Pulls f p c.target := by
  let p := fun x : X => f (turn c a (ContinuousMap.const (Delta 0) x))
  refine ⟨p,fun σ hσ => ?_⟩
  have t := h (turn c a σ) (push_within c (cone_in hc hσ))
  rw [three,turn_zero hc hσ] at t
  change f σ-f (face (turn c a σ) (0:Fin 2).succ)+f (face (turn c a σ) (1:Fin 2).succ)=0 at t
  rw [turn_succ hc hσ,turn_succ hc hσ] at t
  rw [change_diff,two]
  dsimp only [p]
  rw [point,point]
  linear_combination t


end SharpPeriods.PureMeridian
