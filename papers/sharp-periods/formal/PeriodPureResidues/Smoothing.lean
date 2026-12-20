module

public import PeriodPureResidues.Potential

@[expose] public section

/-! # Smoothing the regular parts while retaining all transition functions -/

noncomputable section
open Set Function Filter CategoryTheory Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureResidues
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1} {A:Atlas X} {M:Finset X} (S:PureMarks.System A M)

variable {a:X→ℝ}(ha:∀i∉M,a i=0) {p:X→X→ℝ} (hp:Fits S a p) {i j:X}{z:ℂ}

include ha hp in
theorem smooth_difference (w:z∈domain (S.c i) (S.c j)):ContDiffAt ℝ 2 ((p i-p j) ∘ S.c i) z:=by
  rcases eq_or_ne i j with rfl|n
  · rw [sub_self];exact contDiffAt_const
  let x:=S.c i z
  have k:=unseen S w n
  have e:=hp i j x ((S.c i).map_source w.1) w.2
  have l:=analytic S ha w.1 k
  have m:=analytic S ha (next w) (by rw [same w];exact k)
  rw [same w] at m
  have d:ContDiffAt ℝ 2 (phase S a j x ∘ S.c i) z:=
    (m.comp z ((S.compat _ _ _ w).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq (PureSurface.near w _)
  let t:=p i x+phase S a i x x-(p j x+phase S a j x x)
  refine (((contDiffAt_const (c:=t)).add d).sub l).congr_of_eventuallyEq ?_
  filter_upwards [((S.c i).continuousAt w.1).eventually e] with y h
  change p i (S.c i y)-p j (S.c i y)=t+phase S a j x (S.c i y)-phase S a i x (S.c i y)
  dsimp only [t];linear_combination h

include ha hp in
theorem smooth {J:Finset X}(w:Partition (charts S J)):∃q,Fits S a q ∧ ∀i,Local (S.c i) (q i):=by
  let u (i x:X) := ∑j:J,w.w j x*(p i x-p j x)
  have e (i) (x) : u i x = p i x - ∑j:J,w.w j x*p j x := by
    simp only [u,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,w.cover,one_mul]
  refine ⟨u,fun i j x hi hj => ?_,fun i z hz => ?_⟩
  · filter_upwards [hp i j x hi hj] with y hy
    simp only [e];linear_combination hy
  refine ContDiffAt.sum fun j (_:j∈Finset.univ)=>?_
  by_cases h:S.c i z∈tsupport (w.w j)
  · have k:z∈domain (S.c i) (S.c j):=⟨hz,w.supports j h⟩
    exact ((transition k (S.compat i j z k) (w.local' j j)).1).mul (smooth_difference S ha hp k)
  refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [locally_zero hz h] with y hy
  exact (congrArg (fun t=>t*_) hy).trans (zero_mul _)

end SharpPeriods.PureResidues
