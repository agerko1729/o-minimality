module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import PeriodDomains.Contraction
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Two contractible domains in a finitely punctured complex plane -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable (s : Finset ℂ) (c : ℝ)

def projection := Complex.reCLM + c • Complex.imCLM

theorem exists_slope : ∃ c, InjOn (projection c) s := by
  let bad (p : s × s) := (p.2.val.re - p.1.val.re) / (p.1.val.im - p.2.val.im)
  obtain ⟨a,ha⟩ := (finite_range bad).exists_notMem
  refine ⟨a,fun z hz w hw he => ?_⟩
  change z.re + a*z.im = w.re + a*w.im at he
  have hi : z.im = w.im := by
    by_contra h
    apply ha
    refine ⟨(⟨z,hz⟩,⟨w,hw⟩),?_⟩
    change (w.re-z.re)/(z.im-w.im) = a
    rw [div_eq_iff (sub_ne_zero.mpr h)]
    linarith
  rw [hi] at he
  exact Complex.ext (add_right_cancel he) hi

def height (b : Bool) := if b then Complex.imCLM else -Complex.imCLM

def point (b : Bool) (x y : ℝ) : ℂ :=
  let u := if b then y else -y
  (x-c*u : ℝ) + (u:ℂ)*Complex.I

@[simp] theorem point_x (b : Bool) (x y : ℝ) : projection c (point c b x y) = x := by
  change (point c b x y).re + c*(point c b x y).im = x
  simp [point]

@[simp] theorem point_y (b : Bool) (x y : ℝ) : height b (point c b x y) = y := by
  cases b <;> simp [height,point]

def openSide (b : Bool) : Set ℂ :=
  ⋂ w : s, {z | projection c z ≠ projection c w} ∪ {z | height b w < height b z}

theorem side_open (b : Bool) : IsOpen (openSide s c b) :=
  isOpen_iInter_of_finite fun _ => (isOpen_ne_fun (projection c).continuous continuous_const).union
    (isOpen_lt continuous_const (height b).continuous)

theorem side_mem (b : Bool) {z : ℂ} : z ∈ openSide s c b ↔
    ∀ w : s, projection c z = projection c w → height b w < height b z := by
  simp only [openSide,mem_iInter,mem_union,mem_ofPred_eq,imp_iff_not_or]

theorem both (z : ℂ) : z ∈ openSide s c true ∩ openSide s c false ↔ ∀ w : s, projection c z ≠ projection c w := by
  rw [mem_inter_iff,side_mem,side_mem]
  constructor
  · rintro ⟨u,v⟩ w h
    exact (not_lt_of_ge (u w h).le) (neg_lt_neg_iff.mp (v w h))
  · exact fun h => ⟨fun w he => (h w he).elim,fun w he => (h w he).elim⟩

theorem union (h : InjOn (projection c) s) : openSide s c true ∪ openSide s c false = (s : Set ℂ)ᶜ := by
  ext z
  simp only [mem_union,side_mem,mem_compl_iff,Finset.mem_coe]
  constructor
  · rintro (hz|hz) he <;> exact lt_irrefl _ (hz ⟨z,he⟩ rfl)
  intro hz
  by_cases he : ∃ w : s, projection c z = projection c w
  · obtain ⟨w,hw⟩ := he
    have hi : z.im ≠ w.val.im := by
      intro e
      change z.re + c*z.im = w.val.re + c*w.val.im at hw
      rw [e] at hw
      exact hz ((Complex.ext (add_right_cancel hw) e).symm ▸ w.property)
    have hj (a : s) (ha : projection c z = projection c a) : a = w :=
      Subtype.ext (h a.property w.property (ha.symm.trans hw))
    rcases lt_or_gt_of_ne hi with h₁|h₂
    · exact .inr fun a ha => (hj a ha).symm ▸ neg_lt_neg h₁
    · exact .inl fun a ha => (hj a ha).symm ▸ h₂
  exact .inl fun a ha => (he ⟨a,ha⟩).elim


end SharpPeriods.AlgebraicBundleLine


end

/-! ## Explicit contraction along the rays and across the plane -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

open ContinuousMap

def mix (t : unitInterval) (z w : ℂ) := (1-t.val) • z + t.val • w

theorem same (d : ℂ →L[ℝ] ℝ) {z w : ℂ} (e : d z = d w) (t : unitInterval) :
    d (mix t z w) = d z := by rw [mix,map_add,map_smul,map_smul,← e,← add_smul,sub_add_cancel,one_smul]

theorem higher (d : ℂ →L[ℝ] ℝ) {a : ℝ} {z w : ℂ} (hz : a < d z) (hw : a < d w) (t : unitInterval) :
    a < d (mix t z w) := by
  rw [mix,map_add,map_smul,map_smul]
  exact (convex_Ioi a) hz hw (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

theorem straight {U : Set ℂ} (f g : C(U,U)) (h : ∀ t z, mix t (f z) (g z) ∈ U) : f.Homotopic g :=
  ⟨{ toFun := fun p => ⟨mix p.1 (f p.2) (g p.2),h _ _⟩
     continuous_toFun := by unfold mix; fun_prop
     map_zero_left := fun _ => Subtype.ext (by simp [mix])
     map_one_left := fun _ => Subtype.ext (by simp [mix]) }⟩

variable (s : Finset ℂ) (c : ℝ) (b : Bool)
theorem contractible : ContractibleSpace (openSide s c b) := by
  let U := openSide s c b
  obtain ⟨m,hm⟩ := (finite_range fun w : s => height b w).bddAbove
  have ha (w : s) : height b w < m+1 := (hm (mem_range_self _)).trans_lt (lt_add_one _)
  have hh (x : ℝ) : point c b x (m+1) ∈ U :=
    (side_mem _ _ _).mpr fun w _ => by rw [point_y]; exact ha w
  let g : C(U,U) := ⟨fun z => ⟨point c b (projection c z) (m+1),hh _⟩,by unfold point; fun_prop⟩
  let z₀ : U := ⟨_,hh 0⟩
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨z₀,(straight (ContinuousMap.id U) g ?_).trans (straight g (ContinuousMap.const U z₀) ?_)⟩
  · intro t z
    have ex : projection c z = projection c (g z) := (point_x _ _ _ _).symm
    have ey : height b (g z) = m+1 := point_y _ _ _ _
    apply (side_mem _ _ _).mpr
    intro w he
    have e := ((same _ ex t).symm.trans he)
    exact higher _ ((side_mem _ _ _).mp z.property w e) ((ha w).trans_eq ey.symm) _
  · intro t z
    have e : height b (g z) = height b z₀ := (point_y _ _ _ _).trans (point_y _ _ _ _).symm
    apply (side_mem _ _ _).mpr
    intro w _
    exact (ha w).trans_eq ((point_y _ _ _ _).symm.trans (same _ e t).symm)


end SharpPeriods.AlgebraicBundleLine


end

/-! ## The strips between successive projected punctures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable {s : Finset ℂ} (c : ℝ)

def before (a : Option s) (i : s) := ∃ j : s, a = some j ∧ projection c i ≤ projection c j

@[simp] theorem none_before (i : s) : ¬ before c none i := by simp [before]
@[simp] theorem some_before (i j : s) : before c (some j) i ↔ projection c i ≤ projection c j := by simp [before]

def strip (a : Option s) : Set ℂ := ⋂ i : s, if before c a i then
  {z | projection c i < projection c z} else {z | projection c z < projection c i}

theorem strip_mem (a : Option s) (z : ℂ) : z ∈ strip c a ↔ ∀ i : s,
    if before c a i then projection c i < projection c z else projection c z < projection c i := by
  unfold strip
  rw [mem_iInter]
  exact forall_congr' fun i => by split <;> rfl

theorem strip_open (a : Option s) : IsOpen (strip c a) := by
  apply isOpen_iInter_of_finite
  intro i
  split
  · exact isOpen_lt continuous_const (projection c).continuous
  · exact isOpen_lt (projection c).continuous continuous_const

theorem strip_convex (a : Option s) : Convex ℝ (strip c a) := by
  apply convex_iInter
  intro i
  split
  · exact convex_halfSpace_gt (projection c).toLinearMap.isLinear _
  · exact convex_halfSpace_lt (projection c).toLinearMap.isLinear _

theorem in_both (a : Option s) : strip c a ⊆ openSide s c true ∩ openSide s c false := by
  intro z hz
  refine (both s c z).mpr fun i => ?_
  have hi := (strip_mem _ _ _).mp hz i
  split at hi
  · exact hi.ne'
  · exact hi.ne

theorem nonempty (a : Option s) : (strip c a).Nonempty := by
  cases a with
  | none =>
    obtain ⟨m,hm⟩ := (finite_range fun w : s => projection c w).bddBelow
    refine ⟨point c true (m-1) 0,(strip_mem _ _ _).mpr fun i => ?_⟩
    rw [ite_eq_right (none_before c i),point_x]
    exact (sub_one_lt m).trans_le (hm (mem_range_self _))
  | some j =>
    let t := Finset.univ.filter (fun i : s => projection c j < projection c i)
    have gap : ∃ m, projection c j < m ∧ ∀ i ∈ t, m < projection c i := by
      by_cases h : t.Nonempty
      · obtain ⟨u,hu,h⟩ := t.exists_min_image (fun u => projection c u) h
        obtain ⟨m,hm,h'⟩ := exists_between (Finset.mem_filter.mp hu).2
        exact ⟨m,hm,fun i hi => h'.trans_le (h i hi)⟩
      exact ⟨_,lt_add_one _,fun i hi => (h ⟨i,hi⟩).elim⟩
    obtain ⟨m,hm,hu⟩ := gap
    refine ⟨point c true m 0,(strip_mem _ _ _).mpr fun i => ?_⟩
    rw [point_x]
    split
    · rename_i h
      exact ((some_before _ _ _).mp h).trans_lt hm
    · rename_i h
      exact hu i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge (mt (some_before _ _ _).mpr h)⟩)

theorem cover (z : ℂ) (h : z ∈ openSide s c true ∩ openSide s c false) :
    ∃ a : Option s, z ∈ strip c a := by
  have hn := (both _ _ _).mp h
  let t := Finset.univ.filter (fun i : s => projection c i ≤ projection c z)
  have he (i : s) : i ∈ t ↔ projection c i ≤ projection c z := by simp [t]
  by_cases hs : t.Nonempty
  · obtain ⟨u,hu,hg⟩ := t.exists_max_image (fun i => projection c i) hs
    refine ⟨some u,(strip_mem _ _ _).mpr fun i => ?_⟩
    split
    · rename_i hi
      exact lt_of_le_of_ne (((some_before _ _ _).mp hi).trans ((he _).mp hu)) (hn i).symm
    · rename_i hi
      exact lt_of_not_ge fun hx => hi ((some_before _ _ _).mpr (hg _ ((he _).mpr hx)))
  refine ⟨none,(strip_mem _ _ _).mpr fun i => ?_⟩
  rw [ite_eq_right (none_before c i)]
  exact lt_of_not_ge fun hx => hs ⟨i,(he _).mpr hx⟩

theorem unique (h : InjOn (projection c) s) {a b : Option s} {z : ℂ} (ha : z ∈ strip c a) (hb : z ∈ strip c b) :
    a = b := by
  have eq (i : s) : before c a i ↔ before c b i := by
    have h₁ := (strip_mem _ _ _).mp ha i
    have h₂ := (strip_mem _ _ _).mp hb i
    split at h₁ <;> split at h₂ <;> grind
  rcases a with _|i <;> rcases b with _|j
  · rfl
  · simpa using eq j
  · simpa using eq i
  · have hi : projection c i ≤ projection c j := by simpa using eq i
    have hj : projection c j ≤ projection c i := by simpa using eq j
    exact congrArg some (Subtype.ext (h i.property j.property (le_antisymm hi hj)))


end SharpPeriods.AlgebraicBundleLine


end

/-! ## A finite homological cover of the punctured plane -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable (s : Finset ℂ)

structure Cut where
  slope : ℝ
  good : InjOn (projection slope) s

namespace Cut
variable {s} (A : Cut s)

def U := openSide s A.slope
def label : Fin (s.card+1) ≃ Option s := (Fintype.equivFinOfCardEq (by simp)).symm
def W (i : Fin (s.card+1)) := strip A.slope (label i)
def point (i : Fin (s.card+1)) := (nonempty A.slope (label i)).choose

theorem contains (i) : A.point i ∈ A.W i := (nonempty A.slope _).choose_spec
theorem openU (b : Bool) : IsOpen (A.U b) := side_open _ _ _
theorem openW (i) : IsOpen (A.W i) := strip_open _ _
theorem convex (i) : Convex ℝ (A.W i) := strip_convex _ _
instance contractibleU (b : Bool) : ContractibleSpace (A.U b) := contractible _ _ _
instance contractibleW (i) : ContractibleSpace (A.W i) := (A.convex i).contractibleSpace ⟨_,A.contains i⟩

theorem union : A.U true ∪ A.U false = (s : Set ℂ)ᶜ := AlgebraicBundleLine.union _ _ A.good

theorem both (i : Fin (s.card+1)) : A.W i ⊆ A.U true ∩ A.U false := in_both _ _

theorem mem (i : Fin (s.card+1)) : A.point i ∈ A.U true ∩ A.U false := A.both i (A.contains i)

theorem disjoint {i j : Fin (s.card+1)} {z : ℂ} (hi : z ∈ A.W i) (hj : z ∈ A.W j) : i = j :=
  label.injective (unique _ A.good hi hj)

theorem inter : A.U true ∩ A.U false = ⋃ i, A.W i := by
  refine Subset.antisymm (fun z hz => ?_) (iUnion_subset A.both)
  obtain ⟨a,ha⟩ := cover _ _ hz
  obtain ⟨i,rfl⟩ := label.surjective a
  exact mem_iUnion.mpr ⟨i,ha⟩

theorem joined (z : ℂ) (hz : z ∈ A.U true ∩ A.U false) :
    ∃ i, JoinedIn (A.U true ∩ A.U false) z (A.point i) := by
  rw [A.inter] at hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact ⟨i,((A.convex i).isPathConnected ⟨_,hi⟩ |>.joinedIn z hi _ (A.contains i)).mono (A.both i)⟩

theorem simple (b : Bool) : SimplyConnectedSpace (A.U b) := inferInstance

end Cut

theorem rays : Nonempty (Cut s) := by
  obtain ⟨c,hc⟩ := exists_slope s
  exact ⟨⟨c,hc⟩⟩


end SharpPeriods.AlgebraicBundleLine
