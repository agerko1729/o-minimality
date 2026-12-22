module

public import Speissegger.Recovery.Directional
public import Speissegger.Recovery.Model

@[expose] public section

/-!
# A compact family of stereographic frames

Reflection in the plane orthogonal to a unit vector is its own
inverse. Moving that normal moves the omitted north pole over
the entire unit sphere.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere

set_option autoImplicit false

abbrev Space := Plane × ℝ
def dot (z w : Space) := z.1.1*w.1.1 + z.1.2*w.1.2 + z.2*w.2
def globe : Set Space := {z | dot z z = 1}
def north : Space := ((0,0),1)
def reflect (n z : Space) := z - (2*dot n z) • n
def pole (n : Space) := reflect n north

variable {n p : Space}

theorem north_mem : north ∈ globe := by simp [globe,dot,north]

theorem dot_swap (z w : Space) : dot z w = dot w z := by unfold dot; ring
theorem dot_smul (z w : Space) (c : ℝ) : dot z (c • w) = c * dot z w := by dsimp [dot]; ring
theorem dot_sub (z w v : Space) : dot z (w-v) = dot z w - dot z v := by dsimp [dot]; ring

theorem reflect_dot (hn : n ∈ globe) (z w : Space) : dot (reflect n z) (reflect n w) = dot z w := by
  unfold reflect
  rw [dot_sub,dot_smul,dot_swap (_ - _) w,dot_sub,dot_smul,dot_swap (_ - _) n,
    dot_sub,dot_smul,show dot n n = 1 from hn,dot_swap w z,dot_swap w n]
  ring

theorem reflect_mem (hn : n ∈ globe) (hz : p ∈ globe) : reflect n p ∈ globe := by
  change dot (reflect n p) (reflect n p) = 1
  rw [reflect_dot hn]
  exact hz

theorem reflect_twice (hn : n ∈ globe) (z : Space) : reflect n (reflect n z) = z := by
  unfold reflect
  rw [dot_sub,dot_smul,show dot n n = 1 from hn]
  module

theorem reflect_zero (n : Space) : reflect n 0 = 0 := by simp [reflect,dot]

theorem reflect_ne_zero (hn : n ∈ globe) (z : Space) : reflect n z ≠ 0 ↔ z ≠ 0 :=
  ⟨fun h he => h (by rw [he,reflect_zero]),
    fun h he => h (by rw [← reflect_twice hn z,he,reflect_zero])⟩

theorem north_of_top (hz : p ∈ globe) (ht : p.2 = 1) : p = north := by
  change p.1.1*p.1.1+p.1.2*p.1.2+p.2*p.2=1 at hz
  rw [ht] at hz
  refine Prod.ext (Prod.ext ?_ ?_) ht
  · change p.1.1 = 0
    nlinarith [sq_nonneg p.1.1,sq_nonneg p.1.2]
  change p.1.2 = 0
  nlinarith [sq_nonneg p.1.1,sq_nonneg p.1.2]

theorem globe_bound (hz : p ∈ globe) : ‖p‖ ≤ 1 := by
  simp only [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  change p.1.1*p.1.1+p.1.2*p.1.2+p.2*p.2=1 at hz
  have h₁ := sq_nonneg p.1.1
  have h₂ := sq_nonneg p.1.2
  have h₃ := sq_nonneg p.2
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩⟩ <;> nlinarith

theorem exists_frame (hz : p ∈ globe) : ∃ n ∈ globe, pole n = p := by
  by_cases hp : p.2 = 1
  · rw [north_of_top hz hp]
    refine ⟨((1,0),0),?_,?_⟩ <;> simp [globe,pole,reflect,dot,north]
  have hp' : p.2 < 1 := by
    have h := globe_bound hz
    rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs] at h
    exact lt_of_le_of_ne (le_trans (le_abs_self _) h.2) hp
  let t := Real.sqrt (2*(1-p.2))
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht' : t^2 = 2*(1-p.2) := Real.sq_sqrt (by linarith)
  let n := t⁻¹ • (north-p)
  have hdot : dot (north-p) (north-p) = t^2 := by
    rw [ht']
    change p.1.1*p.1.1+p.1.2*p.1.2+p.2*p.2=1 at hz
    dsimp [dot,north]
    nlinarith
  have hn : n ∈ globe := by
    change dot (t⁻¹ • (north-p)) (t⁻¹ • (north-p)) = 1
    rw [dot_smul,dot_swap,dot_smul,hdot]
    field_simp
  have he : 2*dot n north*t⁻¹ = 1 := by
    rw [dot_swap,show n=t⁻¹ • (north-p) from rfl,dot_smul]
    dsimp [dot,north]
    field_simp
    nlinarith
  refine ⟨n,hn,?_⟩
  change north - (2*dot n north) • (t⁻¹ • (north-p)) = p
  rw [smul_smul,he,one_smul,sub_sub_cancel]

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {x : A} {f g : A → Space}

theorem analytic_dot (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun w => dot (f w) (g w)) x := by
  have h₁ := analyticAt_fst.comp hf
  have h₂ := analyticAt_fst.comp hg
  exact ((((analyticAt_fst.comp h₁).mul (analyticAt_fst.comp h₂)).add
    ((analyticAt_snd.comp h₁).mul (analyticAt_snd.comp h₂))).add
    ((analyticAt_snd.comp hf).mul (analyticAt_snd.comp hg)))

theorem analytic_reflect (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun w => reflect (f w) (g w)) x :=
  hg.sub ((analyticAt_const.mul (analytic_dot hf hg)).smul hf)

theorem globe_compact : IsCompact globe := by
  have hc : Continuous (fun z : Space => dot z z) := continuous_iff_continuousAt.mpr
    (fun _ => (analytic_dot analyticAt_id analyticAt_id).continuousAt)
  exact (isCompact_closedBall (0:Space) 1).of_isClosed_subset (isClosed_eq hc continuous_const)
    (fun _ hz => mem_closedBall_zero_iff.mpr (globe_bound hz))

variable [FiniteDimensional ℝ A] {L : Set Atom}

theorem dot_definable (hf : DefMap L univ f) (hg : DefMap L univ g) :
    DefMap L univ (fun w => dot (f w) (g w)) :=
  ((hf.fst.fst.smul hg.fst.fst).add (hf.fst.snd.smul hg.fst.snd)).add (hf.snd.smul hg.snd)

theorem reflect_definable (hf : DefMap L univ f) (hg : DefMap L univ g) :
    DefMap L univ (fun w => reflect (f w) (g w)) :=
  hg.sub (((DefMap.const (2:ℝ)).smul (dot_definable hf hg)).smul hf)

theorem globe_definable : Definable L globe := by
  let p := DefMap.var (T := L) (X := Space)
  have h := ((dot_definable p p).sub (DefMap.const (1:ℝ))).test Definable.origin
  simpa only [globe,id_eq,mem_singleton_iff,sub_eq_zero] using h

end Speissegger.Sphere
