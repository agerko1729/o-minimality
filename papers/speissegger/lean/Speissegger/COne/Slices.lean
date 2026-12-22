module

public import Speissegger.Recovery.Directional
public import DulacOmin.Selection

@[expose] public section

/-!
# Definable slice operations and unary derivatives

The derivative relation is tested even at potentially singular
points. The exceptional abscissas form a finite set on each
parameter fibre.
-/

noncomputable section
open Set Filter Topology Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.COne

set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Set Atom} {S : Set (A × E)} {F : A × ℝ → ℝ}

theorem slice_definable (hS : Definable L S) (a : A) : Definable L (sliceAt S a) :=
  ((DefMap.const a).pair DefMap.var).test hS

theorem interior_definable (hS : Definable L S) :
    Definable L {w : A × E | w.2 ∈ interior (sliceAt S w.1)} := by
  have he : {w : A × E | w.2 ∈ interior (sliceAt S w.1)} =
      {w | w.2 ∈ closure (sliceAt Sᶜ w.1)}ᶜ := by
    ext ⟨a,x⟩
    change x ∈ interior (sliceAt S a) ↔ x ∉ closure (sliceAt S a)ᶜ
    simp only [closure_compl,mem_compl_iff,not_not]
  rw [he]
  exact hS.compl.slice_closure.compl

theorem local_definable (hS : Definable L S) {f : A → E} (hf : DefMap L univ f) :
    Definable L {a : A | ∀ᶠ x in 𝓝 (f a), (a,x) ∈ S} := by
  have h := (DefMap.var.pair hf).test (interior_definable hS)
  change Definable L {a : A | f a ∈ interior (sliceAt S a)} at h
  simp only [mem_interior_iff_mem_nhds] at h
  exact h

theorem equality {f g : A → E} (hf : DefMap L univ f) (hg : DefMap L univ g) :
    Definable L {z | f z = g z} := by
  simpa only [mem_singleton_iff,sub_eq_zero] using (hf.sub hg).test Definable.origin

theorem derivative_test (hF : DefMap L univ F) :
    Definable L {w : (A × ℝ) × ℝ | HasDerivAt (fun t => F (w.1.1,t)) w.2 w.1.2} := by
  let Q := (A × ℝ) × ℝ
  let S := {w : (Q × ℝ) × ℝ | w.2 ≠ w.1.1.1.2 →
      |(F (w.1.1.1.1,w.2)-F w.1.1.1)/(w.2-w.1.1.1.2)-w.1.1.2| < w.1.2}
  have hs : Definable L S := by
    let k := DefMap.var (T := L) (X := (Q × ℝ) × ℝ)
    let z := k.fst.fst.fst
    let hd := (Recovery.totalQuotient_definable (((z.fst.pair k.snd).map hF).sub (z.map hF))
      (k.snd.sub z.snd)).sub k.fst.fst.snd
    have h : Definable L {w : (Q × ℝ) × ℝ | w.2 ≠ w.1.1.1.2 →
        0-w.1.2 < (F (w.1.1.1.1,w.2)-F w.1.1.1)/(w.2-w.1.1.1.2)-w.1.1.2 ∧
        (F (w.1.1.1.1,w.2)-F w.1.1.1)/(w.2-w.1.1.1.2)-w.1.1.2 < w.1.2} :=
      (equality k.snd z.snd).compl.imp
      ((((DefMap.const (0:ℝ)).sub k.fst.snd).less hd).inter (hd.less k.fst.snd))
    simpa only [S,abs_lt,zero_sub] using h
  let k := DefMap.var (T := L) (X := Q × ℝ)
  have h := ((k.snd.test .positive).imp (local_definable hs k.fst.fst.snd)).every
  have he (a : A) (x b : ℝ) : HasDerivAt (fun t => F (a,t)) b x ↔
      ∀ ε > (0:ℝ), ∀ᶠ t in 𝓝 x, t ≠ x → |(F (a,t)-F (a,x))/(t-x)-b| < ε := by
    rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
    simp only [eventually_nhdsWithin_iff,mem_compl_iff,mem_singleton_iff,Real.dist_eq,slope_def_field]
  simp only [he]
  exact h

def diffSet (F : A × ℝ → ℝ) : Set (A × ℝ) :=
  {w | DifferentiableAt ℝ (fun x => F (w.1,x)) w.2}

def dF (F : A × ℝ → ℝ) := fun w : A × ℝ => deriv (fun x => F (w.1,x)) w.2

theorem diffSet_definable (hF : DefMap L univ F) : Definable L (diffSet F) := by
  have he : diffSet F = {w : A × ℝ | ∃ b : ℝ, HasDerivAt (fun t => F (w.1,t)) b w.2} := by
    ext w
    exact ⟨fun h => ⟨_,h.hasDerivAt⟩,fun ⟨_,h⟩ => h.differentiableAt⟩
  rw [he]
  exact (derivative_test hF).ex

theorem dF_definable (hF : DefMap L univ F) : DefMap L univ (dF F) := by
  let p := DefMap.var (T := L) (X := (A × ℝ) × ℝ)
  have he : graphOn univ (dF F) = {w | HasDerivAt (fun t => F (w.1.1,t)) w.2 w.1.2} ∪
      {w | w.1 ∉ diffSet F ∧ w.2 = 0} := by
    ext ⟨w,b⟩
    simp only [DulacOmin.graphOn,mem_union,mem_ofPred_eq,mem_univ,true_and,dF,diffSet]
    constructor
    · rintro rfl
      by_cases h : DifferentiableAt ℝ (fun t => F (w.1,t)) w.2
      · exact .inl h.hasDerivAt
      exact .inr ⟨h,deriv_zero_of_not_differentiableAt h⟩
    rintro (h | ⟨h,rfl⟩)
    · exact h.deriv
    exact deriv_zero_of_not_differentiableAt h
  rw [DefMap,he]
  exact (derivative_test hF).union ((p.fst.test (diffSet_definable hF)).compl.inter (p.snd.test .origin))

theorem diffSet_cofinite (ht : Tests L) (hF : DefMap L univ F) (a : A) :
    (sliceAt (diffSet F) a)ᶜ.Finite := by
  let f := fun x : ℝ => F (a,x)
  let U := (sliceAt (diffSet F) a)ᶜ
  have hu : Definable L U := (slice_definable (diffSet_definable hF) a).compl
  have hf : DefMap L U f := (((DefMap.const a).pair DefMap.var).map hF).restrict hu (subset_univ _)
  by_contra hi
  have he : U ⊆ Prod.fst '' graphOn U f := fun x hx => ⟨(x,f x),⟨hx,rfl⟩,rfl⟩
  obtain ⟨t,g,hg,hm⟩ := differentiable_choice ht hf.graph (Set.Infinite.mono he hi)
  exact hm.self_of_nhds.1 (hg.congr_of_eventuallyEq (hm.mono fun _ h => h.2))

end Speissegger.COne
