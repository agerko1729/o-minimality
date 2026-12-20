module

public import PeriodRelativeBettiDisc.Deform
public import PeriodRelativeBettiMonodromy.Disc

@[expose] public section

/-!
# A punctured-disc homotopy to an algebraic meromorphic arc
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function Variation.SmoothBase Monodromy CurveTest CurveTest.DiscGerm
open scoped Classical Topology CurveTest.DiscGerm AffineRings
variable {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (Q : Equations B n)
  {t : Fin n → B} {d : Fin n → Derivation ℂ B B} (hc : Variation.Coordinates t d)
  (A : Germ B)

def deformable (c : ℝ) : Prop :=
  ∃ (D : CurveTest.Arc B c) (g : C(unitInterval × punctured c, B →ₐ[ℂ] ℂ)),
    ∀ z : punctured c, g (0,z) = A.point z ∧ g (1,z) = D.point z

theorem deform [Algebra.FiniteType ℂ B] (Q : Equations B n) (hc : Variation.Coordinates t d) :
    ∀ᶠ c in atBot, deformable A c := by
  obtain ⟨x,hx,hr,h⟩ := vary Q hc A
  let a (w : ℂ × ℂ) := if h : Locus Q (x w) then model Q (x w) h else A.point 0
  have ha (w : ℂ × ℂ) (hw : Locus Q (x w)) (b : B) : a w b = val (Q.repr b) (x w) := by
    rw [show a w = _ from dite_eq_left hw,reading]
  have he (b : B) : (fun z => val (Q.repr b) (x (z,1))) =ᶠ[𝓝[≠] (0:ℂ)] (fun z => a (z,1) b) :=
    h.mono fun z hz => (ha _ (hz.2 1 (by simp)).2 b).symm
  let C : Germ B := ⟨fun z => a (z,1),fun b => (hx.eval (Q.repr b)).congr (he b)⟩
  have hi (i : Fin n) : C.germ (t i) ∈ ground := by
    obtain ⟨v,hv,h'⟩ := hr i
    rwa [(C.germ_rep (t i)).unique (h'.congr (he _))]
  filter_upwards [CurveTest.small (h.and C.analytic)] with c hh
  let D : CurveTest.Arc B c := ⟨C.point,fun i z hz hd => (hh z hz hd).2 i,
    C.meromorphic,fun b => DiscMonodromy.algebraic (C.germ_rep b) (coframe (L := K) hc ground C.germ hi b)⟩
  let e : unitInterval × punctured c → ℂ × ℂ := fun u => (u.2.val,(u.1.val:ℂ))
  have hE : Continuous e := (continuous_subtype_val.comp continuous_snd).prodMk
    (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst))
  have hu (u : unitInterval × punctured c) : AnalyticAt ℂ x (e u) ∧ Locus Q (x (e u)) := by
    apply (hh u.2 u.2.property.1 u.2.property.2).1.2
    simpa [Real.norm_eq_abs,abs_of_nonneg u.1.property.1] using u.1.property.2
  have hg : Continuous (fun u => a (e u)) := by
    refine (AffineRings.continuous_iff _).mpr fun b => ?_
    rw [show (fun u => a (e u) b) = (fun u => val (Q.repr b) (x (e u))) from funext fun u => ha _ (hu u).2 b]
    exact continuous_iff_continuousAt.mpr fun u =>
      ((poly_analytic _ _).comp (hu u).1).continuousAt.comp hE.continuousAt
  refine ⟨D,⟨_,hg⟩,fun z => ⟨?_,?_⟩⟩
  · refine AlgHom.ext fun b => ?_
    change a (e (0,z)) b = _
    rw [ha _ (hu (0,z)).2,show e (0,z) = (z.val,0) by simp [e],
      (hh z.val z.property.1 z.property.2).1.1,coords_value]
    exact congrArg (A.point z.val) (Q.affine.lift_eq _)
  change a (e (1,z)) = a (z.val,1)
  simp [e]

theorem standard [Algebra.IsStandardSmooth ℂ B] : ∀ᶠ c in atBot, deformable A c := by
  let _ : Nontrivial B := (A.point 0).toRingHom.domain_nontrivial
  obtain ⟨n,t,d,h⟩ := standard_coordinates B
  exact deform A (smooth_equations h).some h

end SharpPeriods.RelativeBetti.DiscMonodromy
