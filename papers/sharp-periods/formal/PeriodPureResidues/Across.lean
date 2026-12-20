module

public import PeriodPureResidues.LocalForm

@[expose] public section

/-! # Coordinate invariance of the regularized form -/

noncomputable section
open Set Function Filter CategoryTheory Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureResidues
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1} {A:Atlas X} {M:Finset X} (S:PureMarks.System A M)

variable {a:X→ℝ}(ha:∀i∉M,a i=0) {q:X→X→ℝ}(hp:Fits S a q)(hq:∀i,Local (S.c i) (q i))
    {J:Finset X}{r:ℝ}(hr:0<r)(hg:Alone S J r){i j:X}{z:ℂ}

include ha hp hq hr hg in
theorem across (w:z∈domain (S.c i) (S.c j))(m:i∈J)(s:j∈J):
    model S a q r i z=(model S a q r j (trans (S.c i) (S.c j) z)).comp (fderiv ℝ (trans (S.c i) (S.c j)) z):=by
  rcases eq_or_ne i j with rfl|n
  · have e:trans (S.c i) (S.c i)=ᶠ[𝓝 z] id:=by
      filter_upwards [(S.c i).open_source.mem_nhds w.1] with y hy
      exact (S.c i).left_inv hy
    rw [e.eq_of_nhds,e.fderiv_eq,fderiv_id,ContinuousLinearMap.comp_id];rfl
  let x:=S.c i z
  let u:=fun k=>q k+phase S a k x
  have a':=on_overlap S ha hq hr hg w n s
  have b:=on_overlap S ha hq hr hg (show trans (S.c i) (S.c j) z∈domain (S.c j) (S.c i) from
    (trans (S.c i) (S.c j)).map_source w) n.symm m
  rw [same w] at b
  have l:=(b.comp z ((S.compat _ _ _ w).differentiableAt.restrictScalars ℝ).hasFDerivAt).congr_of_eventuallyEq
    (PureSurface.near w (u j))
  have k:=hp i j x ((S.c i).map_source w.1) w.2
  have e:u i ∘ S.c i=ᶠ[𝓝 z]fun y=>(u j ∘ S.c i) y+(u i x-u j x):=by
    filter_upwards [((S.c i).continuousAt w.1).eventually k] with y h
    exact sub_eq_iff_eq_add'.mp h
  exact a'.unique ((l.add_const _).congr_of_eventuallyEq e)

def form :Form (charts S J) where
  a i:=model S a q r i.val
  smooth _ _ k:=(shape S hq hr k).1
  change i j _ h:=across S ha hp hq hr hg h i.prop j.prop

variable (w:Partition (charts S J))

include w in
theorem all_marks :M⊆J:=by
  intro x hx
  obtain ⟨i,_,h⟩:=w.pos x
  rw [S.unique hx (subset_closure h)]
  exact i.prop

include hg in
theorem own {i:J}(k:i.val∈M)(h:‖z-(S.d i).a‖≤r):w.own i z=1:=by
  obtain ⟨t,l⟩:=hg i k z h
  rw [Partition.own,PureSurface.cut,indicator_of_mem t,←w.cover (S.c i z)]
  symm
  apply Finset.sum_eq_single i
  · intro j _ n
    by_contra b
    exact n (Subtype.ext (l j j.prop (w.supports j (subset_tsupport _ b))))
  simp

end SharpPeriods.PureResidues
