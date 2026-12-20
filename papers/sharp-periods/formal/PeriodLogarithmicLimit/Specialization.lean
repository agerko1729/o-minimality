module

public import PeriodLogarithmicLimit.Ramification

@[expose] public section

/-!
# Specializing an arbitrary part of the logarithmic basis
-/

noncomputable section

namespace SharpPeriods.LogarithmicLimit

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open RegularSections (Sect)
open RelativeBetti.Monodromy (forms)
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {m n : ℕ}
open LogarithmicRows
open MarkedLattice (band)
open CurveTest.DiscGerm (K O)
open scoped CurveTest CurveTest.DiscGerm
variable {r : ℕ}

open BoundaryTransport (Tube)
open BoundaryLattice (Sq)
open BoundaryDisc (puncture ramify)
variable (A : Frame P m n) {d : ℤ} (D : PerversePeriods.Realization P d) (C : Chart D.image.M)
  {c : ℝ} (G : Tube C.ring c) (Y : BoundaryMixed.Solution D C G.toGerm c) (e : LogarithmicRows.Slots C.r m n)
  (p : MarkedDisc.Parts (A.values D.image C G.toGerm))
  {V : Sq ℂ C.r} (v : IsUnit V)
  (h : ∀ w : RelativeBetti.Monodromy.left c,A.observed D.image C G Y e w=step e (p.log w.val)*V)
  {b : ℕ} {hb : 0<b} (Q : BoundaryLattice.Chart (ramify Y hb) {0})


section
variable {r : ℕ} (e : LogarithmicRows.Slots r m n) {f : MarkedDisc.Data n m} (p : MarkedDisc.Parts f)
  (V : Sq ℂ r)

theorem analytic (i : Fin r) : AnalyticAt ℂ (fun z => (step e (p.regular z)*V).row i) 0 := by
  obtain ⟨k,rfl⟩ := e.symm.surjective i
  apply AnalyticAt.pi
  intro j
  change AnalyticAt ℂ (fun z => (step e (p.regular z)*V) (e.symm k) j) 0
  simp only [action]
  cases k with
  | inl k => simp only [Sum.elim_inl];exact analyticAt_const
  | inr k =>
    simp only [Sum.elim_inr]
    let a : Fin m → ℂ → ℂ := fun i z => p.regular z k i*V (e.symm (.inl i)) j
    have t (i) : AnalyticAt ℂ (a i) 0 := (p k i).holomorphic.mul analyticAt_const
    apply analyticAt_const.add
    exact (Finset.analyticAt_sum Finset.univ (fun i _ => t i)).congr (.of_forall fun z => Finset.sum_apply ..)

theorem maps (H U : Sq ℂ r) (L : BoundarySpaces.Sub ℂ r) :
    (L.map H.vecMulLinear).map U.vecMulLinear=L.map (H*U).vecMulLinear := by
  rw [← Submodule.map_comp]
  exact congrArg (fun t => L.map t) (LinearMap.ext fun w => Matrix.vecMul_vecMul w H U)
end

include h v
theorem limit (s : Set (Fin m ⊕ Fin n)) :
    BoundaryMixed.limit D C G.toGerm Q (A.sub s)=
      (band ℂ (e ⁻¹' s)).map (step e (p.regular 0)*V).vecMulLinear := by
  let u := fun i (z:ℂ) => (step e (p.regular (z^b))*V).row i
  have hu (i) : AnalyticAt ℂ (u i) 0 := by
    apply (analytic e p V i).comp_of_eq (analyticAt_id.pow b)
    exact zero_pow hb.ne'
  have hu' : (fun i => u i 0)=(step e (p.regular 0)*V).row := by simp [u,hb.ne']
  have hi : LinearIndependent ℂ (fun i => u i 0) := by
    rw [hu']
    exact Matrix.linearIndependent_row_iff_isUnit.mpr ((unit e _).mul v)
  have ha := BoundaryMixed.realizes_frame D C G.toGerm Q (A.part _ (IntegralTraits.rational _ D.arithmetic) s)
  have ht : ∀ᶠ z in 𝓝[≠] (0:ℂ),BoundaryMixed.actual D C G.toGerm Q (A.sub s) z=
      BoundarySpaces.picked u z (e ⁻¹' s) := by
    filter_upwards [matrix A D C G Y e p v h Q] with z hz
    rw [BoundaryMixed.actual,LogarithmicFlags.fiber A _ _ e,maps,hz,LogarithmicFlags.rows]
  rw [BoundaryMixed.limit,BoundarySpaces.picked_limit ha hu hi ht,LogarithmicFlags.rows,
    BoundarySpaces.picked,hu']


end SharpPeriods.LogarithmicLimit
