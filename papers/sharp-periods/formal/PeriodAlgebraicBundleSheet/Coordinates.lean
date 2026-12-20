module

public import PeriodAlgebraicBundleLog
public import PeriodAlgebraicPairs.Away
public import PeriodTube
public import PeriodCochains.Homotopy

@[expose] public section

/-! # Inverting a nonsingular polynomial chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open Filter Topology
open scoped Topology AffineRings
abbrev Vec (I : Type) := I → ℂ
namespace PolynomialChart
open MvPolynomial
variable {I : Type} [Fintype I]
theorem smooth (p : MvPolynomial I ℂ) : ContDiff ℂ ⊤ (fun x => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval_mul,eval_X]; exact hp.mul (contDiff_apply ℂ (fun _ : I => ℂ) i)

theorem differential (p : MvPolynomial I ℂ) (x v : Vec I) :
    fderiv ℂ (fun y => eval y p) x v = ∑ i, eval x (pderiv i p)*v i := by
  have hd (p : MvPolynomial I ℂ) := (smooth p).differentiable (by simp) x
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    simp only [map_add,fderiv_fun_add (hd p) (hd q),add_apply,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hj := hasFDerivAt_apply (𝕜 := ℂ) j x
    simp only [pderiv_mul,eval_mul,eval_add,eval_X,pderiv_X,fderiv_fun_mul (hd p) hj.differentiableAt,
      hj.fderiv,add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.proj_apply,hp,add_mul,Finset.sum_add_distrib]
    rw [add_comm,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl; intro i _; ring
    · simp [Pi.single_apply,apply_ite,ite_mul]

variable (p : I → MvPolynomial I ℂ)
def F (x : Vec I) : Vec I := fun i => eval x (p i)
theorem differentiable : ContDiff ℂ ⊤ (F p) := contDiff_pi.mpr fun i => smooth (p i)
theorem jacobian (x v : Vec I) :
    fderiv ℂ (F p) x v = (AlgebraicBundleResidue.jacobian x p).mulVec v := by
  funext i
  have h := DFunLike.congr_fun (fderiv_apply ((differentiable p).differentiable (by simp) x) i) v
  exact h.symm.trans (differential _ _ _)

theorem inverse (x : Vec I) (h : IsUnit (AlgebraicBundleResidue.jacobian x p).det) :
    ∃ r : Vec I → Vec I, AnalyticAt ℂ r (F p x) ∧
      (∀ᶠ y in 𝓝 x, r (F p y) = y) ∧ (∀ᶠ y in 𝓝 (F p x), F p (r y) = y) := by
  let J := AlgebraicBundleResidue.jacobian x p
  let f := fderiv ℂ (F p) x
  have he : Bijective f := by
    refine ⟨LeftInverse.injective (g := J⁻¹.mulVec) ?_,RightInverse.surjective (g := J⁻¹.mulVec) ?_⟩
    · intro v; rw [show f v = J.mulVec v from jacobian _ _ _,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ h,Matrix.one_mulVec]
    intro v; rw [show f _ = J.mulVec _ from jacobian _ _ _,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ h,Matrix.one_mulVec]
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr he.1) (LinearMap.range_eq_top.mpr he.2)
  have ha := (differentiable p).contDiffAt (x := x)
  have hc : HasStrictFDerivAt (F p) e.toContinuousLinearMap x := ha.hasStrictFDerivAt (by simp)
  exact ⟨_,(ha.to_localInverse hc.hasFDerivAt (by simp)).analyticAt,hc.eventually_left_inverse,hc.eventually_right_inverse⟩
end PolynomialChart

end SharpPeriods.AlgebraicBundleSheet


end

/-! ## The analytic inverse on actual complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open AlgebraicBundleLine Filter Topology
open scoped Topology AffineRings
abbrev Pt := AffineRings.Point
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R I)

def coords (x : Pt R) : Vec I := x ∘ X.frame.x
def ambient (x : Pt R) : Vec X.A := x ∘ X.chart.z
omit [Fintype I] in
theorem continuous_coords : Continuous (coords X) := continuous_pi (fun i => AffineRings.continuous_eval (X.frame.x i))
omit [Fintype I] in
theorem continuous_ambient : Continuous (ambient X) := continuous_pi (fun i => AffineRings.continuous_eval (X.chart.z i))
omit [Fintype I] in
theorem read (x : Pt R) (p : MvPolynomial X.A ℂ) : x (MvPolynomial.aeval X.chart.z p) = MvPolynomial.eval (ambient X x) p :=
  MvPolynomial.comp_aeval_apply _ _ _
omit [Fintype I] in
theorem faithful : Injective (ambient X) := by
  intro x y e
  apply DFunLike.ext _ _
  intro a
  obtain ⟨p,rfl⟩ := X.onto a
  rw [read,read,e]

def pad (v : Vec I) : Vec X.A := fun i => if h : i ∈ range X.chart.label then v h.choose else 0
theorem analytic_pad (x) : AnalyticAt ℂ (pad X) x := by
  apply AnalyticAt.pi
  intro i
  unfold pad
  split
  · exact (contDiff_apply ℂ _ _).contDiffAt.analyticAt
  exact analyticAt_const
theorem at_label (v) (i) : pad X v (X.chart.label i) = v i := by
  have h : X.chart.label i ∈ range X.chart.label := ⟨i,rfl⟩
  rw [pad,dite_eq_left h,X.chart.label.injective h.choose_spec]

theorem image (x : Pt R) : PolynomialChart.F X.chart.q (ambient X x) = pad X (coords X x) := by
  funext i
  rw [PolynomialChart.F,← read]
  by_cases h : i ∈ range X.chart.label
  · obtain ⟨j,rfl⟩ := h
    rw [at_label,X.chart.value]; rfl
  simp [pad,h,X.chart.zero i h]

omit [Fintype I] in
theorem det (x : Pt R) : IsUnit (AlgebraicBundleResidue.jacobian (ambient X x) X.chart.q).det := by
  have h : AlgebraicBundleResidue.jacobian (ambient X x) X.chart.q =
      x.mapMatrix (AlgebraicBundleResidue.jacobian X.chart.z X.chart.q) := by
    ext i j; exact (read X x _).symm
  rw [h,← AlgHom.map_det]; exact X.chart.unit.map _

def assign (x : Pt R) (z : Vec X.A) : Pt R := if h : ∃ v, ambient X v = z then h.choose else x
theorem at_assign (x : Pt R) (z : Vec X.A) (v) (h : PolynomialChart.F X.chart.q z = pad X v) :
    ambient X (assign X x z) = z := by
  have e : ∃ v, ambient X v = z := X.solutions z fun i hi => (congrFun h i).trans (by simp [pad,hi])
  rw [assign,dite_eq_left e]; exact e.choose_spec

structure Local (x : Pt R) where
  f : Vec I → Pt R
  center : f (coords X x) = x
  analytic : ∀ a, AnalyticAt ℂ (fun y => f y a) (coords X x)
  left : ∀ᶠ y in 𝓝 x, f (coords X y) = y
  right : ∀ᶠ y in 𝓝 (coords X x), coords X (f y) = y

theorem inverse (x : Pt R) : Nonempty (Local X x) := by
  obtain ⟨r,ha,hl,hr⟩ := PolynomialChart.inverse X.chart.q _ (det X x)
  rw [image] at ha hr
  let g := r ∘ pad X
  have hg := ha.comp (analytic_pad X (coords X x))
  have he : ∀ᶠ y in 𝓝 (coords X x), PolynomialChart.F X.chart.q (g y) = pad X y :=
    (analytic_pad X _).continuousAt.tendsto.eventually hr
  let f := assign X x ∘ g
  have hf : ∀ᶠ y in 𝓝 (coords X x), ambient X (f y) = g y := he.mono fun y h => at_assign X x _ _ h
  have e : ∀ᶠ y in 𝓝 x, f (coords X y) = y := by
    filter_upwards [(continuous_coords X).continuousAt.tendsto.eventually hf,
      (continuous_ambient X).continuousAt.tendsto.eventually hl] with y hy hz
    rw [image] at hz
    exact faithful X (hy.trans hz)
  refine ⟨f,e.self_of_nhds,?_,e,?_⟩
  · intro a
    obtain ⟨p,rfl⟩ := X.onto a
    apply ((PolynomialChart.smooth p).contDiffAt.analyticAt.comp hg).congr
    filter_upwards [hf] with y hy
    rw [read,hy]; rfl
  filter_upwards [hf,he] with y hy hz
  rw [← hy,image] at hz
  exact funext fun i => by simpa only [at_label] using congrFun hz (X.chart.label i)

end SharpPeriods.AlgebraicBundleSheet


end

/-! ## The coordinate projection is a local homeomorphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open AlgebraicBundleLine Filter Topology
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I] (X : Sheet ℂ R I)

theorem Local.tendsto {x} (h : Local X x) : Tendsto h.f (𝓝 (coords X x)) (𝓝 x) := by
  rw [AffineRings.character_embedding.isInducing.tendsto_nhds_iff,tendsto_pi_nhds]
  intro a
  have e := (h.analytic a).continuousAt.tendsto
  simpa only [comp_apply,h.center] using e

theorem open_map : IsOpenMap (coords X) := by
  refine IsOpenMap.of_nhds_le fun x s hs => ?_
  obtain ⟨h⟩ := inverse X x
  have hd : ∀ᶠ y in 𝓝 (coords X x), coords X (h.f y) ∈ s := h.tendsto X hs
  exact (h.right.and hd).mono fun _ ⟨e,h'⟩ => e ▸ h'

theorem local_homeo : IsLocalHomeomorph (coords X) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  obtain ⟨h⟩ := inverse X x
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp h.left
  refine ⟨s,ho.mem_nhds hx,IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_coords X).comp continuous_subtype_val) ?_ ((open_map X).comp ho.isOpenEmbedding_subtypeVal.isOpenMap)⟩
  exact fun u v e => Subtype.ext ((hs u.property).symm.trans ((congrArg h.f e).trans (hs v.property)))

def split (a : ℂ) : Vec (Option I) ≃ₜ ℂ × Vec I where
  toFun v := (v none-a,fun i => v (some i))
  invFun v i := i.elim (v.1+a) v.2
  left_inv _ := funext fun i => by cases i <;> simp
  right_inv _ := Prod.ext (by simp) rfl
  continuous_toFun := ((continuous_apply none).sub continuous_const).prodMk (continuous_pi fun i => continuous_apply (some i))
  continuous_invFun := continuous_pi fun i => by
    cases i with
    | none => exact continuous_fst.add continuous_const
    | some i => exact (continuous_apply i).comp continuous_snd

def tubeMap (Y : Sheet ℂ R (Option I)) (a : ℂ) : Pt R → ℂ × Vec I := split a ∘ coords Y

theorem local_tube (Y : Sheet ℂ R (Option I)) (a : ℂ) : IsLocalHomeomorph (tubeMap Y a) :=
  (split a).isLocalHomeomorph.comp (local_homeo Y)

end SharpPeriods.AlgebraicBundleSheet


end

/-! ## Tame cochains on complex points of an affine algebra -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheet

open AlgebraicBundleLine Filter Topology
open scoped Topology AffineRings
variable {R I : Type} [CommRing R] [Algebra ℂ R]
abbrev Emb := AffineRings.Affine
variable (E : Emb R)
def frame : Triangulating.Frame (Pt R) E.dim where
  map := ⟨E.store,E.continuous_store⟩
  embedding := by
    let f : Pt R → AffineRings.V (⊥ : Ideal R) := fun x => ⟨x,(show (⊥ : Ideal R) ≤ RingHom.ker x.toRingHom from bot_le)⟩
    have e : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.id
    exact IsEmbedding.subtypeVal.comp ((E.homeo ⊥).isEmbedding.comp e)

theorem described (J : Ideal R) : Cochains.Describes (frame E) (AffineRings.V J) := by
  have e : (frame E).map '' AffineRings.V J = E.locus J := by ext v; exact E.locus_iff.symm
  rw [Cochains.Describes,e]
  exact E.described J

theorem full : Cochains.Describes (frame E) univ := by
  have e : AffineRings.V (⊥ : Ideal R) = univ := eq_univ_of_forall fun x => (show (⊥ : Ideal R) ≤ RingHom.ker x.toRingHom from bot_le)
  rw [← e]; exact described E _

abbrev kind (U : Set (Pt R)) := Cochains.active (frame E).map U
abbrev cochains (U : Set (Pt R)) := (kind E U).total

variable (X : Sheet ℂ R I)
def standard : Emb R := by
  have := X.finiteType
  exact AffineRings.affine R

variable (Y : Sheet ℂ R (Option I)) (a : ℂ)
abbrev central := Tube.fiber (tubeMap Y a)
theorem central_eq : AffineRings.V (Y.ideal a) = central Y a := by
  ext x
  change Ideal.span {Y.param a} ≤ RingHom.ker x.toRingHom ↔ x Y.t - a = 0
  rw [Ideal.span_le,singleton_subset_iff]
  change x (Y.param a) = 0 ↔ _
  simp [Sheet.param]
theorem described_central : Cochains.Describes (frame E) (central Y a) := by rw [← central_eq]; exact described _ _
def fiberHomeo : Pt (Y.Fiber a) ≃ₜ ↥(central Y a) :=
  (AffineRings.quotientHomeo _).trans (Homeomorph.setCongr (central_eq _ _))

theorem fiberHomeo_val (v : Pt (Y.Fiber a)) : (fiberHomeo Y a v).val = v.comp (Y.cut a) := rfl

theorem tube [Fintype I] : Nonempty (Tube.Chart (tubeMap Y a)) := by
  have : TopologicalSpace.MetrizableSpace (Pt R) := (frame (standard Y)).embedding.metrizableSpace
  let _ := TopologicalSpace.metrizableSpaceMetric (Pt R)
  exact Tube.construct _ (local_tube Y a)

end SharpPeriods.AlgebraicBundleSheet
