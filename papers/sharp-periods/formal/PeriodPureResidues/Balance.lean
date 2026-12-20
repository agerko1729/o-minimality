module

public import PeriodPureResidues.Across

@[expose] public section

/-! # Vanishing of the total charge by Stokes' theorem -/

noncomputable section
open Set Function Filter CategoryTheory Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureResidues
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1} {A:Atlas X} {M:Finset X} (S:PureMarks.System A M)

variable {a:X→ℝ}(ha:∀i∉M,a i=0) {q:X→X→ℝ}(hp:Fits S a q)(hq:∀i,Local (S.c i) (q i))
    {J:Finset X}{r:ℝ}(hr:0<r)(hg:Alone S J r){i j:X}{z:ℂ}

variable (w:Partition (charts S J))
include ha hp hq hr hg

theorem density (i:J)(z:ℂ):w.density (form S ha hp hq hr hg) i z=a i * curl (PureAngular.spin r) (z-(S.d i).a):=by
  change w.own i z * curl (model S a q r i) z=_
  by_cases t:z∈(S.c i).source
  · rw [(shape S hq hr t).2]
    by_cases k:i.val∈M
    · rcases le_or_gt ‖z-(S.d i).a‖ r with h|h
      · rw [own S hg w k h,one_mul]
      rw [PureAngular.outside hr h,mul_zero,mul_zero]
    rw [ha i k,zero_mul,mul_zero]
  have h:w.own i z=0:=indicator_of_notMem t _
  rw [h,zero_mul]
  by_cases k:i.val∈M
  · have b:r<‖z-(S.d i).a‖:=lt_of_not_ge fun l=>t (hg _ k _ l).1
    rw [PureAngular.outside hr b,mul_zero]
  rw [ha i k,zero_mul]

include w in
theorem balance [CompactSpace X]:∑i∈M,a i=0:=by
  have t:=w.stokes (form S ha hp hq hr hg) (fun i j z k=>S.compat i j z k)
  simp only [density,integral_const_mul,integral_sub_right_eq_self,←Finset.sum_mul] at t
  have p:∑i:J,a i=0:=(mul_eq_zero.mp t).resolve_right (PureAngular.integral_pos hr).ne'
  rw [Finset.sum_coe_sort] at p
  exact (Finset.sum_subset (all_marks S w) (fun i _ h=>ha i h)).trans p

end SharpPeriods.PureResidues
