module

public import PeriodDeligneComplex.Levels

@[expose] public section

/-! # Maps of weight filtrations and naturality of the exact sequences -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Levels
variable (T : Levels P) (S : Levels Q) {σ : ℂ →+* ℂ} (f : C.E →ₛₗ[σ] D.E)

structure Filtered : Prop where
  weight : ∀ i, (T.W i).v ≤ (S.W i).v.comap f
  degree : ∀ k x, Q.part k (f x)=f (P.part k x)
  diff : ∀ x,D.d (f x)=f (C.d x)

namespace Filtered
variable {T S f} (h : Filtered T S f)
include h

theorem proj (k : ℤ) (x) : DeligneComplex.proj Q k (f x)=f (DeligneComplex.proj P k x) := by
  cases k
  · exact h.degree _ _
  exact (map_zero f).symm

theorem atStage (i k) : (T.stage i).Action (S.stage i) k k f :=
  Band.action _ _ _ _ _ (h.weight i) bot_le (h.proj k) h.diff
theorem atLayer (i k) : (T.layer i).Action (S.layer i) k k f :=
  Band.action _ _ _ _ _ (h.weight _) (h.weight i) (h.proj k) h.diff
abbrev step (i k) := (h.atStage i k).map
abbrev grade (i k) := (h.atLayer i k).map

theorem inclusion (i k x) : h.step (i+1) k (inc (T.step i) k x) = inc (S.step i) k (h.step i k x) := by
  obtain ⟨u,rfl⟩ := (T.stage i).onto k x
  rfl
theorem projection (i k x) : h.grade i k (res (T.W i) (T.W (i+1)) k x)
    = res (S.W i) (S.W (i+1)) k (h.step (i+1) k x) := by
  obtain ⟨u,rfl⟩ := (T.stage (i+1)).onto k x
  rfl
theorem boundary (i j k) (e : j+1=k) (x) : h.step i k (conn (T.W i) (T.W (i+1)) j k e x)
    = conn (S.W i) (S.W (i+1)) j k e (h.grade i j x) := by
  obtain ⟨u,rfl⟩ := (T.layer i).onto j x
  exact congrArg ((S.stage i).cls k) (Subtype.ext (h.diff u.val).symm)

end Filtered

variable {T}

def induced (J : Conjugation C.E) (h : Filtered T T J.bar) : T.Reality where
  stage i k := ⟨h.step i k,by
    intro x;obtain ⟨u,rfl⟩ := (T.stage i).onto k x
    exact congrArg _ (Subtype.ext (J.invol u.val))⟩
  layer i k := ⟨h.grade i k,by
    intro x;obtain ⟨u,rfl⟩ := (T.layer i).onto k x
    exact congrArg _ (Subtype.ext (J.invol u.val))⟩
  inc i k x := (h.inclusion i k x).symm
  res i k x := (h.projection i k x).symm
  conn i j k e x := (h.boundary i j k e x).symm

end Levels

end SharpPeriods.DeligneComplex


end

/-! ## A graded quasi-isomorphism induces an isomorphism on every step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Levels.Filtered
variable {T : Levels P} {S : Levels Q} {f : C.E →ₗ[ℂ] D.E} (h : Filtered T S f)

def Quasi := ∀ i k, Bijective (h.grade i k)

theorem Quasi.step {h : Filtered T S f} (g : h.Quasi) (i : ℕ) (k : ℤ) :
    Bijective (h.step i k) := by
  induction i generalizing k with
  | zero =>
    exact ⟨fun x y _ => (T.empty _ _).trans (T.empty _ _).symm,fun x =>
      ⟨0,(map_zero _).trans (S.empty _ _).symm⟩⟩
  | succ i ih =>
    let u := T.step i
    let v := S.step i
    let a := T.W i
    let b := T.W (i+1)
    let c := S.W i
    let d := S.W (i+1)
    constructor
    · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
      intro x hx
      have er : x ∈ (res a b k).ker := by
        apply (g i k).1
        rw [h.projection,show h.step (i+1) k x=0 from hx,map_zero,map_zero]
      rw [center_exact u k] at er
      obtain ⟨y,rfl⟩ := er
      have ey : h.step i k y ∈ (inc v k).ker := by
        rw [LinearMap.mem_ker,← h.inclusion]
        exact hx
      rw [left_exact v (k-1) k (by omega)] at ey
      obtain ⟨z,ez⟩ := ey
      obtain ⟨w,rfl⟩ := (g i (k-1)).2 z
      rw [← h.boundary] at ez
      change y ∈ (inc u k).ker
      rw [left_exact u (k-1) k (by omega)]
      exact ⟨w,(ih k).1 ez⟩
    intro x
    obtain ⟨y,ey⟩ := (g i k).2 (res c d k x)
    have er : y ∈ (conn a b k (k+1) rfl).ker := by
      apply (ih (k+1)).1
      rw [h.boundary,ey,map_zero,← LinearMap.mem_ker,right_exact v k (k+1) rfl]
      exact ⟨x,rfl⟩
    rw [right_exact u k (k+1) rfl] at er
    obtain ⟨z,rfl⟩ := er
    have ex : x-h.step (i+1) k z ∈ (res c d k).ker := by
      rw [LinearMap.mem_ker,map_sub,← h.projection,ey,sub_self]
    rw [center_exact v k] at ex
    obtain ⟨t,et⟩ := ex
    obtain ⟨w,rfl⟩ := (ih k).2 t
    exact ⟨inc u k w+z,by rw [map_add,h.inclusion,et,sub_add_cancel]⟩

namespace Quasi
variable {h} (g : h.Quasi)
abbrev source (i k) := LinearEquiv.ofBijective (h.step i k) (g.step i k)
abbrev target (i k) := LinearEquiv.ofBijective (h.grade i k) (g i k)
end Quasi

end Levels.Filtered

end SharpPeriods.DeligneComplex


end

/-! ## Transport through zigzags of filtered quasi-isomorphisms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Levels

variable {E : System} {U : Grade E}

structure Passage (T : Levels P) (S : Levels Q) where
  step : ∀ i k,(T.stage i).coh k ≃ₗ[ℂ] (S.stage i).coh k
  grade : ∀ i k,(T.layer i).coh k ≃ₗ[ℂ] (S.layer i).coh k
  inclusion : ∀ i k x,step (i+1) k (inc (T.step i) k x) = inc (S.step i) k (step i k x)
  projection : ∀ i k x, grade i k (res (T.W i) (T.W (i+1)) k x)
    = res (S.W i) (S.W (i+1)) k (step (i+1) k x)
  boundary : ∀ i j k (e : j+1=k) x, step i k (conn (T.W i) (T.W (i+1)) j k e x)
    = conn (S.W i) (S.W (i+1)) j k e (grade i j x)

variable {T : Levels P} {S : Levels Q} {V : Levels U}

def Filtered.Quasi.passage {f : C.E →ₗ[ℂ] D.E} {h : Filtered T S f} (g : h.Quasi) :
    Passage T S := ⟨g.source,g.target,h.inclusion,h.projection,h.boundary⟩

namespace Passage
variable (e : Passage T S)

def symm : Passage S T where
  step i k := (e.step i k).symm
  grade i k := (e.grade i k).symm
  inclusion i k x := by
    apply (e.step (i+1) k).injective
    rw [LinearEquiv.apply_symm_apply,e.inclusion,LinearEquiv.apply_symm_apply]
  projection i k x := by
    apply (e.grade i k).injective
    rw [LinearEquiv.apply_symm_apply,e.projection,LinearEquiv.apply_symm_apply]
  boundary i j k h x := by
    apply (e.step i k).injective
    rw [LinearEquiv.apply_symm_apply,e.boundary,LinearEquiv.apply_symm_apply]

def trans (f : Passage S V) : Passage T V where
  step i k := (e.step i k).trans (f.step i k)
  grade i k := (e.grade i k).trans (f.grade i k)
  inclusion i k x := (congrArg _ (e.inclusion i k x)).trans (f.inclusion i k _)
  projection i k x := (congrArg _ (e.projection i k x)).trans (f.projection i k _)
  boundary i j k h x := (congrArg _ (e.boundary i j k h x)).trans (f.boundary i j k h _)

def pull (R : S.Reality) : T.Reality where
  stage i k := (R.stage i k).transfer (e.step i k).symm
  layer i k := (R.layer i k).transfer (e.grade i k).symm
  inc i k x := by
    change inc _ k ((e.step i k).symm ((R.stage i k).bar (e.step i k x))) =
      (e.step (i+1) k).symm ((R.stage (i+1) k).bar (e.step (i+1) k (inc _ k x)))
    rw [e.inclusion,← R.inc]
    exact (e.symm.inclusion ..).symm
  res i k x := by
    change res _ _ k ((e.step (i+1) k).symm ((R.stage (i+1) k).bar (e.step (i+1) k x))) =
      (e.grade i k).symm ((R.layer i k).bar (e.grade i k (res _ _ k x)))
    rw [e.projection,← R.res]
    exact (e.symm.projection ..).symm
  conn i j k h x := by
    change conn _ _ j k h ((e.grade i j).symm ((R.layer i j).bar (e.grade i j x))) =
      (e.step i k).symm ((R.stage i k).bar (e.step i k (conn _ _ j k h x)))
    rw [e.boundary,← R.conn]
    exact (e.symm.boundary i j k h _).symm

theorem real_step (R : S.Reality) (i k) :
    ((e.pull R).stage i k).Real (R.stage i k) (e.step i k).toLinearMap :=
  ((R.stage i k).real_transfer (e.step i k).symm).symm

theorem real_grade (R : S.Reality) (i k) :
    ((e.pull R).layer i k).Real (R.layer i k) (e.grade i k).toLinearMap :=
  ((R.layer i k).real_transfer (e.grade i k).symm).symm

theorem weight (i k j) (hj : j ≤ i) :
    (T.weight i k j).map (e.step i k).toLinearMap = S.weight i k j := by
  induction i, hj using Nat.le_induction with
  | base => rw [T.weight_last,S.weight_last,Submodule.map_top,LinearEquiv.range]
  | succ i hi ih =>
    have eq : (e.step (i+1) k).toLinearMap.comp (inc (T.step i) k) =
        (inc (S.step i) k).comp (e.step i k).toLinearMap := LinearMap.ext (e.inclusion i k)
    rw [T.weight_succ i k j hi,S.weight_succ i k j hi,← Submodule.map_comp,eq,Submodule.map_comp,ih]

end Passage
end Levels

end SharpPeriods.DeligneComplex
