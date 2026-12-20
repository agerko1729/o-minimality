module

public import PeriodSaitoDifferential.Classify

@[expose] public section

/-!
# Simultaneous lifts of the Hodge and extended weight filtrations
-/

noncomputable section

namespace SharpPeriods.SaitoDifferential

open Set Function Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryV BoundaryMinimal
open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryCyclic (meet)
set_option autoImplicit false

variable {r : ℕ} {A : Sq K r} (h : Specializable A) {W : Submodule K (Row K r)}
  {U R : Submodule O (Row K r)}


variable (p : MapsTo (operator A) W W) (s : Stable A U) (u : Localizes U W)
include h p s u
theorem lift {b : ℚ} (hb : 0≤b) (x : complex (V A b)) (v : x.val∈W)
    (y : gr A b x∈grade A b U) : x.val∈U := by
  obtain ⟨z,t,e⟩ := y
  have d : x.val-z.val∈higher A b := (BoundaryV.represents x z).mp e.symm
  obtain ⟨a,ha,m⟩ := ((properties h).above b _).mp d
  exact (sub_add_cancel x.val z.val) ▸ U.add_mem (positive h p s u ⟨nested h (hb.trans_lt ha) m,W.sub_mem v (u.le t)⟩) t

theorem plus {b : ℚ} (hb : 0≤b) (c : grade A b R⊓induced A b W≤grade A b (meet R W)) :
    grade A b R⊓grade A b U≤grade A b (R⊓U) := by
  rintro x ⟨hx,y⟩
  have a : x∈grade A b (W.restrictScalars O) := grade_le (A:=A) b u.le y
  obtain ⟨v,⟨m,n⟩,rfl⟩ := c ⟨hx,a⟩
  exact in_grade _ ⟨m,lift h p s u hb v n y⟩

open BoundaryFiltered (term graded Cut startFlag d_graded)
open BoundaryCompatibility (Active Exact)
variable {F : ℤ → Submodule K (Row K r)} (g : BoundaryFiltered.Hodge A F) (P : Submodule O (Row K r))
  (c : Cut A P)

omit p u in
include c in
theorem negative {b : ℚ} (hb : b<0)
    (q : ∀ i,graded (b+1) g P i⊓grade A (b+1) U≤grade A (b+1) (term g P i⊓U)) (i : ℤ) :
    graded b g P i⊓grade A b U≤grade A b (term g P i⊓U) := by
  rintro z ⟨hz,hx⟩
  obtain ⟨x,hf,rfl⟩ := (d_graded h b g P hb.le ((c.right h).trans (nested h hb)) i).ge hz
  obtain ⟨y,hy,he⟩ := (derivative_iso h b s hb.ne).ge hx
  have e := (d_iso h b hb.ne).1 he
  subst y
  apply differentiate h b (U:=term g P i⊓U) (P:=term g P (i+1)⊓U)
    (fun _ a => ⟨(startFlag g P).filtered A i a.1,s a.2⟩)
  exact q _ ⟨hf,hy⟩

include c
theorem joint (v : Active g P W) (a : ℚ) (i : ℤ) :
    grade A a (term g P i⊓U)=graded a g P i⊓grade A a U := by
  have pos (b : ℚ) (hb : 0≤b) (j : ℤ) := plus h p s u hb (v b j).ge
  have all (n : ℕ) (b : ℚ) (hb : 0≤b+n) (j : ℤ) :
      graded b g P j⊓grade A b U≤grade A b (term g P j⊓U) := by
    induction n generalizing b j with
    | zero => exact pos b (by simpa using hb) j
    | succ n ih =>
      rcases lt_or_ge b 0 with z|z
      · exact negative h s g P c z (ih (b+1) (by push_cast at hb;linarith)) j
      exact pos b z j
  obtain ⟨n,hn⟩ := exists_nat_gt (-a)
  exact le_antisymm (le_inf (grade_le _ inf_le_left) (grade_le _ inf_le_right)) (all n a (by linarith) i)

theorem exact (v : Active g P W) (a : ℚ) (i : ℤ) :
    Exact (V A a) (term g P i) U :=
  (BoundaryCompatibility.exact_iff _ _ _).mpr
    ((BoundaryCompatibility.detects h _ _).mp (fun b => joint h p s u g P c v b i) a)


end SharpPeriods.SaitoDifferential
