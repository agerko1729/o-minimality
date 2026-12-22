module

public import Speissegger.Prepare.Bounded

@[expose] public section

/-!
# Algebraic size times an analytic unit

Products and quotients preserve this class. Of a sum and its
corresponding difference at least one has no cancellation. If their
product is in the class as well, we recover the other by division.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

variable {α : Type} {U : Generic α} {f g : RealAt α} {a b : ℝ}

namespace Bounded

theorem add (h : Bounded U f a) (k : Bounded U g b) : Bounded U (f+g) (a+b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1+z.2) (analyticAt_fst.add analyticAt_snd)

theorem sub (h : Bounded U f a) (k : Bounded U g b) : Bounded U (f-g) (a-b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1-z.2) (analyticAt_fst.sub analyticAt_snd)

theorem mul (h : Bounded U f a) (k : Bounded U g b) : Bounded U (f*g) (a*b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1*z.2) (analyticAt_fst.mul analyticAt_snd)

theorem div (h : Bounded U f a) (k : Bounded U g b) (hb : b ≠ 0) : Bounded U (f/g) (a/b) :=
  (h.pair k).comp (v := fun z : ℝ × ℝ => z.1/z.2) (analyticAt_fst.div analyticAt_snd hb)

end Bounded

def Factor (U : Generic α) (f : RealAt α) :=
  ∃ q v a, RealExpr U q ∧ Bounded U v a ∧ a ≠ 0 ∧ f =ᶠ[U.base] q*v

namespace Factor

theorem congr (h : Factor U f) (he : f =ᶠ[U.base] g) : Factor U g := by
  obtain ⟨q,v,a,hq,hv,ha,hf⟩ := h
  exact ⟨q,v,a,hq,hv,ha,he.symm.trans hf⟩

theorem expr (h : RealExpr U f) : Factor U f :=
  ⟨f,1,1,h,Bounded.const U 1,one_ne_zero,.of_forall fun _ => (mul_one _).symm⟩

theorem unit (h : Bounded U f a) (ha : a ≠ 0) : Factor U f :=
  ⟨1,f,a,RealExpr.const U 1,h,ha,.of_forall fun _ => (one_mul _).symm⟩

theorem const (U : Generic α) (a : ℝ) : Factor U (fun _ => a) := expr (RealExpr.const U a)

theorem parameter (U : Generic α) (f : α → ℝ) : Factor U (fun t => f t.1) :=
  expr (RealExpr.parameter U f)

theorem mul (h : Factor U f) (k : Factor U g) : Factor U (f*g) := by
  obtain ⟨q,v,a,hq,hv,ha,hf⟩ := h
  obtain ⟨r,w,b,hr,hw,hb,hg⟩ := k
  refine ⟨q*r,v*w,a*b,hq.mul hr,hv.mul hw,mul_ne_zero ha hb,?_⟩
  filter_upwards [hf,hg] with z h k
  simp only [Pi.mul_apply,h,k]
  ring

theorem div (h : Factor U f) (k : Factor U g) : Factor U (f/g) := by
  obtain ⟨q,v,a,hq,hv,ha,hf⟩ := h
  obtain ⟨r,w,b,hr,hw,hb,hg⟩ := k
  refine ⟨q/r,v/w,a/b,hq.div hr,hv.div hw hb,div_ne_zero ha hb,?_⟩
  filter_upwards [hf,hg] with z h k
  simp only [Pi.mul_apply,Pi.div_apply,h,k]
  exact mul_div_mul_comm ..

theorem neg (h : Factor U f) : Factor U (-f) :=
  ((const U (-1)).mul h).congr (.of_forall fun _ => neg_one_mul _)

theorem either (h : Factor U f) : f =ᶠ[U.base] 0 ∨ ∀ᶠ z in U.base, f z ≠ 0 := by
  obtain ⟨q,v,a,hq,hv,ha,hf⟩ := h
  by_cases hh : q =ᶠ[U.line] 0
  · left
    filter_upwards [hf,hq.trace.lift_eq (RealExpr.const U 0).trace hh] with z h k
    exact h.trans (by simp [k])
  right
  filter_upwards [hf,hq.lift_ne (Ultrafilter.eventually_not.mpr hh),
    hv.tendsto.eventually_ne ha] with z h k l
  exact h.symm ▸ mul_ne_zero k l

theorem bounded (h : Factor U f) (ht : Tendsto f U.line (𝓝 b)) : Bounded U f b := by
  obtain ⟨q,v,a,hq,hv,ha,hf⟩ := h
  have he : (fun z => f z / v z) =ᶠ[U.base] q := by
    filter_upwards [hf,hv.tendsto.eventually_ne ha] with z h k
    rw [h,Pi.mul_apply,mul_div_cancel_right₀ _ k]
  have hlim := (ht.div (hv.tendsto.mono_left U.line_le) ha).congr' (he.filter_mono U.line_le)
  simpa [ha] using ((Bounded.expr hq hlim).mul hv).congr hf.symm

theorem divided (h : Factor U f) (k : Factor U g) (hle : ∀ᶠ t in U.line, |g t| ≤ |f t|) :
    ∃ l : ℝ, Bounded U (g/f) l := by
  have hh : Icc (-1:ℝ) 1 ∈ U.line.map (g/f) := by
    change ∀ᶠ t in U.line, -1 ≤ g t / f t ∧ g t / f t ≤ 1
    filter_upwards [hle] with z hz
    by_cases hh : f z = 0
    · simp [hh]
    apply abs_le.mp
    rw [abs_div,div_le_one (abs_pos.mpr hh)]
    exact hz
  obtain ⟨l,_,hl⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hh
  exact ⟨l,(k.div h).bounded hl⟩

theorem nonsingular_sum (h : Factor U f) (k : Factor U g)
    (hle : ∀ᶠ t in U.line, |g t| ≤ |f t|) : Factor U (f+g) ∨ Factor U (f-g) := by
  rcases h.either with hh|hh
  · exact .inl (k.congr (hh.mono fun z hz => by simp [hz]))
  obtain ⟨l,hl⟩ := h.divided k hle
  by_cases he : 1+l ≠ 0
  · left
    refine (h.mul (unit ((Bounded.const U 1).add hl) he)).congr ?_
    filter_upwards [hh] with z hz
    change f z*(1+g z/f z) = f z+g z
    field_simp
  right
  have he' : 1-l ≠ 0 := by push Not at he; linarith
  refine (h.mul (unit ((Bounded.const U 1).sub hl) he')).congr ?_
  filter_upwards [hh] with z hz
  change f z*(1-g z/f z) = f z-g z
  field_simp

theorem add_of_norm (h : Factor U f) (k : Factor U g)
    (hn : Factor U ((f+g)*(f-g))) : Factor U (f+g) := by
  have hh : Factor U (f+g) ∨ Factor U (f-g) := by
    by_cases hle : ∀ᶠ t in U.line, |g t| ≤ |f t|
    · exact h.nonsingular_sum k hle
    rcases k.nonsingular_sum h ((Ultrafilter.eventually_not.mpr hle).mono fun _ ht =>
      le_of_not_ge ht) with hu | hu
    · exact .inl (add_comm g f ▸ hu)
    · exact .inr (by simpa using hu.neg)
  rcases hh with hh | hh
  · exact hh
  rcases hh.either with he | he
  · refine ((const U 2).mul h).congr ?_
    filter_upwards [he] with z h
    change f z-g z=0 at h
    change 2*f z=f z+g z
    linarith
  exact (hn.div hh).congr (he.mono fun z hz => mul_div_cancel_right₀ _ hz)

end Factor
end Speissegger.Prepare
