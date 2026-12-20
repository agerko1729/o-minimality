module

public import PeriodPureResidues.Smoothing

@[expose] public section

/-! # Local differential forms near each puncture -/

noncomputable section
open Set Function Filter CategoryTheory Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureResidues
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1} {A:Atlas X} {M:Finset X} (S:PureMarks.System A M)

variable {a:X→ℝ}(ha:∀i∉M,a i=0) {q:X→X→ℝ}(hp:Fits S a q)(hq:∀i,Local (S.c i) (q i))
    {J:Finset X}{r:ℝ}(hr:0<r)(hg:Alone S J r){i j:X}{z:ℂ}

def model (a:X→ℝ)(q:X→X→ℝ) (r:ℝ) (i:X):ℂ→Cov:=
  fderiv ℝ (q i ∘ S.c i) + fun z=>a i • PureAngular.turn (S.d i).a r z

include hr hq in
theorem shape (k:z∈(S.c i).source):ContDiffAt ℝ 1 (model S a q r i) z ∧
    curl (model S a q r i) z=a i * curl (PureAngular.spin r) (z-(S.d i).a):=by
  have t:=hq i z k
  have d:=differential t
  have v:ContDiffAt ℝ 1 (PureAngular.turn (S.d i).a r) z:=(PureAngular.turn_smooth hr _).contDiffAt
  have e:ContDiffAt ℝ 1 (fun z=>a i • PureAngular.turn (S.d i).a r z) z:=(contDiffAt_const (c:=a i)).smul v
  refine ⟨d.add e,?_⟩
  rw [model,curl_add (d.differentiableAt one_ne_zero) (e.differentiableAt one_ne_zero),curl_d t,zero_add,
    curl_smul (differentiableAt_const _) (v.differentiableAt one_ne_zero),PureAngular.shift _ hr]
  simp [PureSurface.wedge]

include ha hr hg hq in
theorem on_overlap (w:z∈domain (S.c i) (S.c j))(n:i≠j)(m:j∈J):
    HasFDerivAt ((q i+phase S a i (S.c i z)) ∘ S.c i) (model S a q r i z) z:=by
  let x:=S.c i z
  have t:HasFDerivAt (phase S a i x ∘ S.c i) (a i • PureAngular.turn (S.d i).a r z) z:=by
    by_cases s:i∈M
    · have d:r<‖z-(S.d i).a‖:=lt_of_not_ge fun u=>n ((hg _ s _ u).2 _ m w.2).symm
      have k:x∈(S.d i).U:=S.marked i s ▸ (show x∈S.inner i from ⟨(S.c i).map_source w.1,unseen S w n⟩)
      have y:z∈((S.d i).side ((S.d i).choose x)).source:=by
        have l:=((S.d i).side ((S.d i).choose x)).map_target ((S.d i).chosen k)
        change (S.c i).symm (S.c i z)∈_ at l
        rwa [(S.c i).left_inv w.1] at l
      have b:=imCLM.differentiableAt.comp z (((S.d i).analytic y).differentiableAt.restrictScalars ℝ)
      have e:=b.hasFDerivAt.const_mul (a i)
      rw [←PureAngular.localForm _ hr d y]
      exact e
    rw [show phase S a i x=0 from funext fun _=>by rw [phase,ha i s,zero_mul];rfl,ha i s,zero_smul]
    exact hasFDerivAt_const _ _
  exact ((hq i z w.1).differentiableAt (by norm_num)).hasFDerivAt.add t

end SharpPeriods.PureResidues
