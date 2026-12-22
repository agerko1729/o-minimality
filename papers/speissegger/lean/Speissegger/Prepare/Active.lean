module

public import Speissegger.Prepare.Algebra
public import Speissegger.Prepare.Kernel
public import Speissegger.Prepare.Maximum

@[expose] public section

/-!
# Finding an active frozen analytic germ

If the kernel does not vanish on the selected region, it is
a base factor times an analytic family whose frozen state germ
is nonzero. No order or transversality assumption is needed.
-/

noncomputable section
open Filter Set Hilbert16.Interior Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare.Kernel

variable {α : Type} {U : Generic α} {y : ℝ} {z : Point α → ℝ}

theorem normalize (A : Kernel U y) (hz : Tendsto z U.tested (𝓝 y)) :
    A.eval z =ᶠ[U.tested] 0 ∨
      ∃ (d : RealAt α) (B : Kernel U y), Factor U d ∧
        (∀ᶠ t in U.base, d t ≠ 0) ∧ B.active ∧
        ∀ᶠ x in U.tested, A.eval z x = d (project x) * B.eval z x := by
  let H := fun w : A.E.X × ℝ => A.F (w.1,y+w.2)
  have ha : AnalyticAt ℝ H (A.p,0) := A.analytic.comp_of_eq
    (analyticAt_fst.prod (analyticAt_const.add analyticAt_snd)) (by simp)
  obtain ⟨T⟩ := finiteTaylor ha
  let c := T.coeff ∘ A.β
  have hc : Bounded U c (T.coeff A.p) := A.bounded.comp T.coeffAnalytic
  have ht : Tendsto (fun x : Point α => z x-y) U.tested (𝓝 0) := by
    simpa using hz.sub_const y
  have he : ∀ᶠ x in U.tested, A.eval z x =
      T.kernel ((A.β (project x),c (project x)),z x-y) := by
    filter_upwards [((A.bounded.tendsto.comp U.from_base).prodMk_nhds ht).eventually
      T.identity] with x h
    simpa only [eval,H,c,Function.comp_apply,FiniteTaylor.kernel,add_sub_cancel] using h
  rcases Factor.normalize (fun i => (hc.component i).factor) with h | ⟨d,v,u,hd,hn,hv,hu,h⟩
  · left
    filter_upwards [he,U.from_base.eventually h] with x hx hh
    simp [hx,hh,FiniteTaylor.kernel]
  right
  let B : Kernel U y :=
    { E := pack T.Param
      β := fun t => (A.β t,v t)
      p := (A.p,u)
      bounded := A.bounded.pair hv
      F := fun w => T.kernel (w.1,w.2-y)
      analytic := (T.kernel_analytic u).comp_of_eq
        (analyticAt_fst.prod (analyticAt_snd.sub analyticAt_const)) (by simp) }
  refine ⟨d,B,hd,hn,?_,?_⟩
  · intro h
    apply T.kernel_order u hu
    have hl : Tendsto (fun t : ℝ => y+t) (𝓝 0) (𝓝 y) := by
      simpa using ((tendsto_const_nhds (x := y)).add (tendsto_id (α := ℝ) (x := 𝓝 0)))
    filter_upwards [hl.eventually h] with t hh
    simpa [frozen,B] using hh
  filter_upwards [he,U.from_base.eventually h] with x hx hh
  rw [hx,hh,T.kernel_smul]
  rfl

end Speissegger.Prepare.Kernel
