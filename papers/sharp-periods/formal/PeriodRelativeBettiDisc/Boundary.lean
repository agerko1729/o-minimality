module

public import PeriodRelativeBettiDisc.Lift

@[expose] public section

/-!
# Holomorphic discs in an arbitrary ambient scheme at a stratum boundary
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function CategoryTheory AlgebraicGeometry AlgebraicBundle CurveTest GeometricPeriods Monodromy
open scoped Classical Topology Schemes AffineRings CurveTest.DiscGerm

variable {S T : Schemes.Space} (g : ℂ → Schemes.Point T)

def MeromorphicMap := ∃ (U : Op T) (A : Germ (Op.ring U)), g =ᶠ[𝓝[≠] (0:ℂ)] (fun z => Op.point U (A.point z))

theorem at_boundary (h : HodgeComparison.Curve g 0) : MeromorphicMap g := by
  obtain ⟨U,hU,_⟩ := Op.neighborhood ⊤ (Schemes.origin (g 0)) trivial
  have hu : g 0 ∈ Op.locus U := hU
  let a (z : ℂ) := if hz : g z ∈ Op.locus U then Op.char U hz else Op.char U hu
  have ha : ∀ᶠ z in 𝓝 (0:ℂ), g z ∈ Op.locus U :=
    (HodgeComparison.curve_continuous h).eventually ((Op.open_locus U).mem_nhds hu)
  have hh (b : Op.ring U) : AnalyticAt ℂ (fun z => a z b) 0 := by
    have he := h.analytic U hu b
    have hx : AnalyticAt ℂ (fun z : ℂ => fun _ : Fin 1 => z) 0 := AnalyticAt.pi fun _ => analyticAt_id
    apply (he.comp (f := fun z : ℂ => fun _ : Fin 1 => z) hx).congr
    filter_upwards [ha] with z hz
    change Op.value U b (g z) = _
    rw [show a z = _ from dite_eq_left hz,Op.value_eq _ _ hz]
  refine ⟨U,⟨a,fun b => (hh b).meromorphicAt⟩,?_⟩
  filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with z hz
  rw [show a z = _ from dite_eq_left hz,Op.point_char]

variable (i : S ⟶ T) [IsImmersion i.left] [LocallyOfFiniteType T.hom]

def Visits := ∃ᶠ z in 𝓝[≠] (0:ℂ), Schemes.origin (g z) ∈ range i.left

theorem nearby [LocallyOfFiniteType S.hom] (h : MeromorphicMap g) (v : Visits g i) :
    ∃ (V : Op S) (B : Germ (Op.ring V)), g =ᶠ[𝓝[≠] (0:ℂ)] (fun z => points i (Op.point V (B.point z))) := by
  obtain ⟨U,A,hA⟩ := h
  let _ : Algebra.FiniteType ℂ (Op.ring U) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart U).ring)
  have hv := locally_closed U A i.left.isLocallyClosed_range
  obtain ⟨z,hz,he,hv⟩ := (v.and_eventually (hA.and hv)).exists
  rw [he] at hz
  obtain ⟨V,B,hB⟩ := lifting i U A (hv.mp hz)
  exact ⟨V,B,hA.trans hB⟩

variable [Smooth S.hom]

def GoodLift (c : ℝ) (f : C(punctured c,Schemes.Point S)) : Prop :=
  (∀ z : punctured c, points i (f z) = g z.val) ∧ Meromorphic f ∧
    ∀ (P : Pair S) (a : punctured c) (δ : Path a a), Conclusion P (δ.map f.continuous)

theorem unique (h : MeromorphicMap g) (v : Visits g i) :
    ∀ᶠ c in atBot, ∃! f, GoodLift g i c f := by
  obtain ⟨V,A,ha⟩ := nearby g i h v
  filter_upwards [CurveTest.small (ha.and A.analytic)] with c hc
  let f : C(punctured c,Schemes.Point S) :=
    ⟨fun z => Op.point V (A.point z),(Op.embedding V).continuous.comp
      ((AffineRings.continuous_iff (fun z : punctured c => A.point z)).mpr fun a =>
        continuous_iff_continuousAt.mpr fun z => ((hc z.val z.property.1 z.property.2).2 a).continuousAt.comp
          continuous_subtype_val.continuousAt)⟩
  have hm : Meromorphic f := ⟨V,A,.of_forall fun _ _ => rfl⟩
  have he (z : punctured c) : points i (f z) = g z.val := (hc z.val z.property.1 z.property.2).1.symm
  refine ⟨f,⟨he,hm,fun P _ δ => puncture f P hm δ⟩,fun f' h' => ?_⟩
  exact ContinuousMap.ext fun z => Schemes.along_inj i ((h'.1 z).trans (he z).symm)

theorem boundary (h : HodgeComparison.Curve g 0) (v : Visits g i) :
    ∀ᶠ c in atBot, ∃! f, GoodLift g i c f := unique g i (at_boundary g h) v

end SharpPeriods.RelativeBetti.DiscMonodromy
