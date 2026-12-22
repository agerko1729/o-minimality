module
public import PatchData
public import LineQuestion
public import Speissegger.Intrinsic.Chart
public import Mathlib.Tactic.Linarith

/-!
# From local analytic data to a finite set of weighted patches

An analytic extension on a closed box makes a restricted analytic symbol
available. The smaller Euclidean ball has connected spherical slices.
-/

@[expose] public section
noncomputable section
open Set
namespace Speissegger.AnalyticLines
open Question FamilyQuestion Cyclicity
set_option autoImplicit false

open Metric Filter Topology

variable {k : ℕ} {K : Set (Param k)} {ι : Type}

def Refines (L : Family K ι) (P : Patch k) (i : ι) : Prop :=
  P.active ⊆ L.D i ∧ EqOn P.V (L.V i) (P.active ∩ (K ×ˢ sphere))

private def projected (V : Point k → Space) (w : Point k) : Space :=
  Sphere.extend V w - dot w.2 (Sphere.extend V w) • w.2

private theorem tangent (V : Point k → Space) (w : Point k) (h : w.2 ∈ sphere) :
    dot w.2 (projected V w) = 0 := by
  change Sphere.dot w.2 (Sphere.extend V w - Sphere.dot w.2 (Sphere.extend V w) • w.2) = 0
  rw [Sphere.dot_sub, Sphere.dot_smul, show Sphere.dot w.2 w.2 = 1 from h, mul_one, sub_self]

/-- Radial extension as in the sphere cyclicity proof, at one point of a patch. -/
private theorem projected_at (L : Family K ι) (a : Param k) (p : Space) (i : ι)
    (ha : a ∈ K) (hp : p ∈ sphere) (hi : (a,p) ∈ L.D i) :
    AnalyticAt ℝ (projected (L.V i)) (a,p) := by
  obtain ⟨n,hn,hv,hf⟩ := L.analytic a ha p hp i hi
  have hpn : p ∈ Sphere.visible n := ⟨hp,hv⟩
  have hr : AnalyticAt ℝ (fun q : Space => Sphere.read n (Sphere.radial q)) p :=
    (Sphere.analytic_read hn hpn).comp_of_eq (Sphere.analytic_radial hp) (Sphere.radial_eq hp)
  have hc : AnalyticAt ℝ (fun t : Point k => (t.1,Sphere.read n (Sphere.radial t.2))) (a,p) :=
    analyticAt_fst.prod (hr.comp_of_eq analyticAt_snd rfl)
  change AnalyticAt ℝ (fun w : Param k × Plane => L.V i (w.1,Sphere.paint n w.2))
    (a,Sphere.read n p) at hf
  have h : AnalyticAt ℝ (Sphere.extend (L.V i)) (a,p) := by
    refine (hf.comp_of_eq hc (by simp [Sphere.radial_eq hp])).congr ?_
    filter_upwards [(continuous_snd.tendsto (a,p)).eventually (Sphere.radial_visible hpn)] with t ht
    exact congrArg (fun v => L.V i (t.1,v)) (Sphere.paint_read hn ht)
  exact h.sub ((Sphere.analytic_dot analyticAt_snd h).smul analyticAt_snd)

private theorem near_center (c w : Point k) (r : ℝ) (hr : 0 ≤ r)
    (hw : 0 ≤ gap c r w) : dist w c ≤ r := by
  let d : Fin k → ℝ := fun i => (w.1 i - c.1 i)^2
  let t := w.2 - c.2
  have h : 0 ≤ r^2 - (∑ i, d i) - (t.1.1^2 + t.1.2^2 + t.2^2) := by
    simpa only [gap, dot, pow_two, d, t] using hw
  have hd (i) : 0 ≤ d i := sq_nonneg _
  have hs : 0 ≤ ∑ i, d i := Finset.sum_nonneg (fun i _ => hd i)
  have ha := sq_nonneg t.1.1
  have hb := sq_nonneg t.1.2
  have hc := sq_nonneg t.2
  have aux {u : ℝ} (hu : u^2 ≤ r^2) : |u| ≤ r := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq]
    have hi : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ i)
    exact aux (show d i ≤ r^2 by linarith)
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  change (|t.1.1| ≤ r ∧ |t.1.2| ≤ r) ∧ |t.2| ≤ r
  exact ⟨⟨aux (by linarith),aux (by linarith)⟩,aux (by linarith)⟩

/-- A closed coordinate box inside the neighbourhood, containing a
    smaller open neighbourhood of the point. -/
private theorem local_box (x : Point k) {U : Set (Point k)} (hU : U ∈ 𝓝 x) :
    ∃ a b : Coords k, (coordinates k ⁻¹' Icc a b) ∈ 𝓝 x ∧
      (coordinates k ⁻¹' Icc a b) ⊆ U := by
  let e := coordinates k
  have hu : e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    e.symm.continuous.continuousAt (by simpa only [e.symm_apply_apply] using hU)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hu
  have hr' := half_pos hr
  let a := fun i => e x i - r/2
  let b := fun i => e x i + r/2
  have eq : Icc a b = closedBall (e x) (r/2) := by
    ext y
    rw [mem_Icc,mem_closedBall,dist_pi_le_iff hr'.le]
    simp only [Pi.le_def,Real.dist_eq,abs_le,a,b]
    constructor
    · rintro ⟨h₁,h₂⟩ i
      specialize h₁ i
      specialize h₂ i
      constructor <;> linarith
    intro h
    constructor <;> intro i <;> obtain ⟨h₁,h₂⟩ := h i <;> linarith
  refine ⟨a,b,?_,?_⟩
  · rw [eq]
    exact e.continuous.continuousAt (closedBall_mem_nhds (e x) hr')
  intro w hw
  have hv : e w ∈ closedBall (e x) (r/2) := eq ▸ hw
  simpa only [mem_preimage,e.symm_apply_apply] using hsub (closedBall_subset_ball (half_lt_self hr) hv)

private theorem local_patch (L : Family K ι) {w : Point k} (hw : w ∈ K ×ˢ sphere) :
    ∃ (P : Patch k) (i : ι), w ∈ P.active ∧ Refines L P i := by
  rcases w with ⟨a,p⟩
  obtain ⟨i,hi⟩ := L.cover a hw.1 p hw.2
  let V := projected (L.V i)
  have hv := projected_at L a p i hw.1 hw.2 hi
  obtain ⟨l,h,hh,hsub⟩ := local_box (a,p)
    (inter_mem ((L.domains i).mem_nhds hi) hv.eventually_analyticAt)
  obtain ⟨t,ht,ht'⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨r,hr,hs⟩ := exists_between (lt_min ht (show (0 : ℝ) < 1 by norm_num))
  have enclosed (z : Point k) (hz : 0 ≤ gap (a,p) r z) : coordinates k z ∈ Icc l h :=
    ht' (mem_ball.mpr ((near_center _ _ _ hr.le hz).trans_lt (lt_min_iff.mp hs).1))
  let P : Patch k :=
    ⟨(a,p),hw.2,r,hr,(lt_min_iff.mp hs).2,l,h,enclosed,V,
      fun _ h' => (hsub h').2,tangent _⟩
  have hdom : P.active ⊆ L.D i := fun z hz => (hsub (enclosed z hz.le)).1
  refine ⟨P,i,?_,hdom,?_⟩
  · change 0 < gap (a,p) r (a,p)
    simpa [gap,dot] using sq_pos_of_pos hr
  rintro ⟨b,q⟩ ⟨hq',hb,hq⟩
  change projected (L.V i) (b,q) = L.V i (b,q)
  rw [projected,Sphere.extend_eq _ _ hq,L.tangent b hb q hq i (hdom hq'),zero_smul,sub_zero]

private theorem active_open (P : Patch k) : IsOpen P.active := by
  apply isOpen_lt continuous_const
  unfold gap dot
  fun_prop

theorem patch_cover (L : Family K ι) (hk : IsCompact K) :
    ∃ (m : ℕ) (P : Fin m → Patch k) (idx : Fin m → ι),
      (∀ i, Refines L (P i) (idx i)) ∧
      ∀ w ∈ K ×ˢ sphere, ∃ i, w ∈ (P i).active := by
  classical
  let H := K ×ˢ sphere
  choose P idx ha hL using fun x : H => local_patch L x.property
  obtain ⟨s, hs⟩ := (hk.prod Sphere.globe_compact).elim_finite_subcover
    (fun x : H => (P x).active) (fun x => active_open _) (by
      intro x hx
      exact mem_iUnion_of_mem (⟨x,hx⟩ : H) (ha ⟨x,hx⟩))
  let e := Fintype.equivFin s
  refine ⟨_,fun j => P (e.symm j).val,fun j => idx (e.symm j).val,
    fun j => hL (e.symm j).val,?_⟩
  intro w hw
  obtain ⟨x,hx,hp⟩ := mem_iUnion₂.mp (hs hw)
  exact ⟨e ⟨x,hx⟩,by simpa using hp⟩

end Speissegger.AnalyticLines
