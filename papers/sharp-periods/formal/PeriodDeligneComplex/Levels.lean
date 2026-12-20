module

public import PeriodDeligneComplex.Strict

@[expose] public section

/-! # A weight filtration and compatible real structures on its subquotient cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

structure Levels (P : Grade C) where
  W : ℕ → Face P
  first : W 0 = Face.bot P
  mono : Monotone (fun i => (W i).v)

namespace Levels

variable (T : Levels P)
abbrev stage (i : ℕ) := (T.W i).base
abbrev layer (i : ℕ) := (T.W (i+1)).grade (T.W i)
theorem step (i : ℕ) : (T.W i).v ≤ (T.W (i+1)).v := T.mono (Nat.le_add_right ..)

abbrev weight (i : ℕ) (k : ℤ) (j : ℕ) := (T.stage i).image k (T.W j).v

theorem weight_first (i k) : T.weight i k 0=⊥ := by
  unfold weight
  rw [T.first]
  exact (T.stage i).first k

theorem weight_last (i k) : T.weight i k i=⊤ := (T.stage i).last k

theorem weight_succ (i k j) (hj : j ≤ i) : T.weight (i+1) k j=(T.weight i k j).map (inc (T.step i) k) :=
  inc_image _ _ _ (T.mono hj)

theorem empty (k : ℤ) (x : (T.stage 0).coh k) : x=0 := by
  have hm : x∈T.weight 0 k 0 := by rw [T.weight_last];exact Submodule.mem_top
  rw [T.weight_first] at hm;exact hm

/-- Only the real structures on subquotient cohomology and their naturality
are used. A comparison to a real complex need only preserve weights. -/
structure Reality where
  stage : ∀ i k, Conjugation ((T.stage i).coh k)
  layer : ∀ i k, Conjugation ((T.layer i).coh k)
  inc : ∀ i k,(stage i k).Real (stage (i+1) k) (DeligneComplex.inc (T.step i) k)
  res : ∀ i k,(stage (i+1) k).Real (layer i k) (DeligneComplex.res (T.W i) (T.W (i+1)) k)
  conn : ∀ i j k (e : j+1=k),
    (layer i j).Real (stage i k) (DeligneComplex.conn (T.W i) (T.W (i+1)) j k e)

variable {T}
theorem Reality.stable (R : T.Reality) (i : ℕ) (k : ℤ) (j : ℕ) (hj : j ≤ i) :
    T.weight i k j ≤ (T.weight i k j).comap (R.stage i k).bar := by
  induction i, hj using Nat.le_induction with
  | base => rw [T.weight_last,Submodule.comap_top]
  | succ i hj ih =>
    rw [T.weight_succ i k j hj]
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,ih hv,R.inc i k v⟩

variable (R : T.Reality) (F : Filtration P)
abbrev stageFlags (i k) := (T.stage i).flags k F (R.stage i k)
abbrev layerFlags (i k) := (T.layer i).flags k F (R.layer i k)

/-- Deligne's purity and strictness hypotheses on each associated graded complex. -/
structure Hypotheses (b : ℤ) (l : ℕ) : Prop where
  strict : ∀i<l,(T.layer i).Strict F
  pure : ∀i<l,∀ k,(layerFlags R F i k).Pure (k+b+i)

structure Result (b : ℤ) (l : ℕ) : Prop where
  strict : (T.stage l).Strict F
  mixed : ∀ k,(stageFlags R F l k).Mixed (T.weight l k) (k+b) l

end Levels

end SharpPeriods.DeligneComplex


end

/-! ## Deligne's mixed complex theorem by successive exact sequences -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComplex
open Deligne AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

namespace Levels
variable {T : Levels P} (R : T.Reality) (F : Filtration P) (b : ℤ)

theorem zero : Result R F b 0 := by
  constructor
  · change (T.W 0).base.Strict F
    rw [T.first,Face.strict_iff]
    intro k p x hx _ _
    change x=0 at hx
    subst x
    exact ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,map_zero _,rfl⟩
  intro k
  have : Subsingleton ((T.stage 0).coh k) := ⟨fun x y => (T.empty k x).trans (T.empty k y).symm⟩
  exact ⟨fun _ => ⟨⟨0,Subsingleton.elim ..⟩,⟨0,Subsingleton.elim ..⟩⟩,T.weight_first ..,
    T.weight_last ..,fun _ h => by omega,fun _ h => by omega,fun _ h => by omega⟩

theorem connection (l : ℕ) (j k : ℤ) (e : j+1=k) :
    (layerFlags R F l j).Maps (stageFlags R F l k) (conn (T.W l) (T.W (l+1)) j k e) :=
  (R.conn l j k e).maps (fun p => (connecting _ _ _ _ e).image (F.diff p))

variable {R F b} {l : ℕ} (h : Result R F b l)
    (pure : ∀k,(layerFlags R F l k).Pure (k+b+l))

include pure h
theorem Result.connect (j k : ℤ) (e : j+1=k) :
    (layerFlags R F l j).Strict (stageFlags R F l k) (conn (T.W l) (T.W (l+1)) j k e) ∧
    ∀ i < l, Disjoint (T.weight l k i) (conn (T.W l) (T.W (l+1)) j k e).range := by
  have ht : (layerFlags R F l j).Pure (k+b+l-1) := by
    rw [show k+b+(l:ℤ)-1=j+b+l by omega]
    exact pure j
  exact Flags.top_weight ht (h.mixed k) (connection R F l j k e)

theorem Result.succ (s : (T.layer l).Strict F) : Result R F b (l+1) := by
  let e := T.step l
  refine ⟨induct_strict F e h.strict s (fun k => (h.connect pure k (k+1) rfl).1 false),?_⟩
  intro k
  have left : Flags.Left (layerFlags R F l (k-1)) (stageFlags R F l k)
      (stageFlags R F (l+1) k) (conn (T.W l) (T.W (l+1)) (k-1) k (by omega))
      (inc e k) (T.weight l k) (k+b) l :=
    ⟨by rw [show k+b+(l:ℤ)-1=k-1+b+l by omega]; exact pure (k-1),h.mixed k,
      connection _ _ _ _ _ (by omega),(R.inc l k).maps (fun _ => (inclusion e k).image le_rfl),
      (R.inc l k).strict (inc_strict F e s k),left_exact e _ _ (by omega)⟩
  have right : Flags.Right (stageFlags R F (l+1) k) (layerFlags R F l k)
      (stageFlags R F l (k+1)) (res (T.W l) (T.W (l+1)) k)
      (conn (T.W l) (T.W (l+1)) k (k+1) rfl) (T.weight l (k+1)) (k+b) l :=
    ⟨pure k,by rw [show k+b+1=k+1+b by omega]; exact h.mixed (k+1),connection _ _ _ _ _ (by omega),
      (R.res l k).maps (fun _ => (restriction _ _ k).image le_rfl),
      (R.res l k).strict (res_strict F e h.strict k),right_exact e _ _ rfl⟩
  exact Flags.splice left right (center_exact e k) (T.weight_succ l k) (T.weight_last ..)

omit pure h
/-- The mixed Hodge complex theorem with a real structure on the cohomology
exact sequences. The weight on degree k is shifted by k. -/
theorem Hypotheses.result (hyp : Hypotheses R F b l) (i : ℕ) (hi : i ≤ l) :
    Result R F b i := by
  induction i with
  | zero => exact zero R F b
  | succ i ih => exact (ih (by omega)).succ (hyp.pure i hi) (hyp.strict i hi)

end Levels

end SharpPeriods.DeligneComplex
