module

public import PeriodPureResidues.Shift

@[expose] public section

/-! # Isolating finitely many small neighborhoods of the punctures -/

noncomputable section
open Set Function Filter CategoryTheory Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureResidues
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1} {A:Atlas X} {M:Finset X} (S:PureMarks.System A M)

abbrev charts (J:Finset X) (j:J):=S.c j

theorem partition [CompactSpace X] [T2Space X]:∃s:Finset X,Nonempty (Partition (charts S s)):=by
  choose f hf hp hn eq hc using fun x => bump (S.c x) (S.patch x).mem
  let u := fun x => {y | 0<f x y}
  have k (x : X) : x∈u x := by change 0<f x x; rw [eq]; norm_num
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover u (fun x => isOpen_lt continuous_const (hc x))
    (fun y _ => mem_iUnion_of_mem y (k y))
  let g (y : X) := ∑x : s,f x y
  have p (y : X) : 0<g y := by
    obtain ⟨x,hx,z⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact Finset.sum_pos' (fun x _ => hn x y) ⟨⟨x,hx⟩,Finset.mem_univ _,z⟩
  let w : s → X → ℝ := fun x y => f x y / g y
  refine ⟨s,⟨w,fun x => ?_,fun j y => div_nonneg (hn j y) (p y).le,fun j => ?_,fun j l z hz => ?_⟩⟩
  · dsimp only [w];rw [←Finset.sum_div];exact div_self (p x).ne'
  · refine (closure_mono (show support (w j) ⊆ support (f j) from ?_)).trans (hf j)
    intro x h' k'
    exact h' (by simp [w,k'])
  · have t (x : s) := local_all S.compat (hf x) (hp x) j.val z hz
    exact (t l).div (ContDiffAt.sum fun x (_ : x∈Finset.univ) => t x) (p _).ne'

variable (J:Finset X)
def Alone (r:ℝ):=∀x∈M,∀z:ℂ,‖z-(S.d x).a‖≤r →
  z∈(S.c x).source ∧ ∀j∈J,S.c x z∈(S.d j).full→j=x

theorem uniform :∃r>0,Alone S J r:=by
  have p (x:X)(hx:x∈M):∀ᶠz in 𝓝 (S.d x).a,
      z∈(S.c x).source ∧ ∀j∈J,S.c x z∈(S.d j).full→j=x:=by
    have u (j:X):∀ᶠy in 𝓝 x,y∈(S.d j).full→j=x:=by
      by_cases a:j=x
      · exact .of_forall fun _ _=>a
      have k:x∉closure (S.d j).full:=fun l=>a (S.unique hx l).symm
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds k] with y hy hu
      exact (hy (subset_closure hu)).elim
    have v:∀ᶠy in 𝓝 (S.c x (S.d x).a),∀j∈J,y∈(S.d j).full→j=x:=by
      change ∀ᶠy in 𝓝 (S.d x).center,_
      rw [(S.patch x).center]
      exact (eventually_all_finset J).mpr fun j _=>u j
    exact Filter.Eventually.and ((S.c x).open_source.mem_nhds (S.d x).src)
      (((S.c x).continuousAt (S.d x).src).eventually v)
  have k:∀ᶠr in 𝓝 (0:ℝ),Alone S J r:=by
    apply (eventually_all_finset M).mpr
    intro x hx
    obtain ⟨d,hd,t⟩:=Metric.mem_nhds_iff.mp (p x hx)
    filter_upwards [gt_mem_nhds hd] with r hr z hz
    exact t (Metric.mem_ball.mpr (by rw [dist_eq_norm];exact hz.trans_lt hr))
  exact (Filter.Eventually.and (self_mem_nhdsWithin (s:=Ioi (0:ℝ))) (k.filter_mono nhdsWithin_le_nhds)).exists

end SharpPeriods.PureResidues
