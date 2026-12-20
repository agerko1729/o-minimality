module

public import PeriodAlgebraicBundlePeriod
public import PeriodAlgebraicBundleExtension

@[expose] public section

/-! # Semialgebraic tests for closed subsegments in analytic coordinate charts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleApproach

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
open AlgebraicBundlePeriod
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D)
open Stokes.Description
namespace Segment
def c (j) := (P.axis j).choose
def d (j) := (P.axis j).choose_spec.choose
theorem form (j i) : P.p i (D.x j)=c P j+d P j*(i.val:ℂ) := (P.axis j).choose_spec.choose_spec i
def locus (a b : Time) : Set (Pt K) := {x | (x P.τ).im=0 ∧ a.val ≤ (x P.τ).re ∧ (x P.τ).re ≤ b.val ∧
    ∀j,x (D.x j)=c P j+d P j*x P.τ}
theorem whole (a b : Time) (i : G.Node) :
    Cochains.Describes (frame (E i)) (Inside.locus S (locus P a b) i) := by
  let F := E i
  let v (k) := F.value (algebraMap K (S.R i) k)
  have eq (k x) : v k (F.store x) = S.projection i x k := F.value_store _ _
  let T := v P.τ
  let f := fun z => (T z).im=0 ∧ a.val≤(T z).re ∧ (T z).re≤b.val ∧
    ∀j,v (D.x j) z=c P j+d P j*T z
  have hp (k) : AffineRings.CPoly (v k) := F.polynomial _
  have hd : Described f :=
    ((hp _).imag.eqv (Poly.const 0)).both (((Poly.const _).le (hp _).real).both
      (((hp _).real.le (Poly.const _)).both (Described.all fun j =>
        (hp (D.x j)).eqv ((AffineRings.CPoly.const _).add ((AffineRings.CPoly.const _).mul (hp P.τ))))))
  have he (y) : f (F.store y) ↔ y∈Inside.locus S (locus P a b) i := by
    simp only [f,T,eq];rfl
  refine ((AlgebraicBundleSheet.full F).both hd).of_iff fun z => ?_
  constructor
  · rintro ⟨⟨y,_,rfl⟩,h⟩;exact ⟨y,(he y).mp h,rfl⟩
  rintro ⟨y,h,rfl⟩;exact ⟨⟨y,mem_univ _,rfl⟩,(he y).mpr h⟩
variable (C : Window D x) (h : P.area ⊆ C.region)
include h in
theorem piece (a b : Time) : P.p '' Icc a b = locus P a b ∩ C.region := by
  ext y;constructor
  · rintro ⟨i,hi,rfl⟩;refine ⟨?_,h (mem_range_self i)⟩
    unfold locus;rw [mem_ofPred_eq,P.time]
    exact ⟨rfl,hi.1,hi.2,fun j => form P j i⟩
  rintro ⟨⟨him,hlo,hhi,hval⟩,hr⟩
  let i : Time := ⟨(y P.τ).re,a.prop.1.trans hlo,hhi.trans b.prop.2⟩
  have he : y P.τ=i.val := Complex.ext rfl him
  have eq : Window.y (D := D) (p := x) (P.p i) = Window.y (D := D) (p := x) y := by
    funext j;change P.p i (D.x j) - _ = y (D.x j) - _
    rw [form,hval,he]
  exact ⟨i,⟨hlo,hhi⟩,(C.right (h (mem_range_self i))).symm.trans ((congrArg C.place eq).trans (C.right hr))⟩
include h in
theorem capture (a b : Time) : Inside.Captures S E (P.p '' Icc a b) := by
  rw [piece P C h]
  exact fun i => (whole S E P a b i).relative (C.isOpen.preimage (S.projection i).continuous)
include h in
theorem encoded : Encoded S E P.p := by
  have hh := capture S E P C h
  have hu : Icc (0:Time) 1=univ := Icc_bot_top
  have hl (a : Time) : Icc 0 a=Iic a := Icc_bot
  have hr (a : Time) : Icc a 1=Ici a := Icc_top
  refine ⟨?_,fun a => ⟨?_,?_⟩⟩
  · rw [← image_univ,← hu];exact hh _ _
  · change Inside.Captures S E (P.p '' Iic a);rw [← hl];exact hh _ _
  · change Inside.Captures S E (P.p '' Ici a);rw [← hr];exact hh _ _
end Segment

end SharpPeriods.AlgebraicBundleApproach


end

/-! ## Centering the inverse of the algebraic coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleApproach

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
open AlgebraicBundlePeriod
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D)
open RationalEtale (coords)
open AlgebraicBundleExtension SharpLN.LN
namespace Window
variable (C : Window D x)
abbrev pos (x : Pt K) := RationalEtale.coords D.x x
def lift : RationalSections.Local D.x x where
  g y := C.place (y-pos (D := D) x)
  center := by rw [sub_self,C.center_eq]
  analytic b := by
    have e : (fun y => C.place y b) =ᶠ[𝓝 0] C.B.value b ∘ C.Q.point := by
      filter_upwards [C.Q.isOpen.eventually_mem C.Q.origin] with y hy
      rw [Function.comp_apply,← C.store hy,C.B.value_store]
    have hc := (C.Q.analytic b _ C.Q.origin).congr e.symm
    let z := pos (D := D) x
    have ht : AnalyticAt ℂ (fun y => y - z) z := analyticAt_id.sub analyticAt_const
    exact hc.comp_of_eq ht (sub_self _)
  right := by
    let z := pos (D := D) x
    have ht : Tendsto (fun y => y-z) (𝓝 z) (𝓝 0) := by
      have h := (continuous_id.sub (continuous_const (y := z))).tendsto z
      change Tendsto _ _ (𝓝 (z-z)) at h
      rwa [sub_self] at h
    filter_upwards [ht.eventually (C.Q.isOpen.eventually_mem C.Q.origin)] with y hy
    have e : pos (D := D) (C.place (y-z))-z=y-z := C.left hy
    exact sub_left_inj.mp e
  left := by
    filter_upwards [C.isOpen.eventually_mem C.origin] with y hy
    exact C.right hy
end Window

end SharpPeriods.AlgebraicBundleApproach


end

/-! ## Straight segments at every point in every differential coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleApproach

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
open AlgebraicBundlePeriod
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D)
open RationalEtale (coords)
open AlgebraicBundleExtension SharpLN.LN
namespace Window
variable (C : Window D x)
variable (i : Fin m)
def displacement (a : ℂ) (t : Time) : Space m := (a*(t.val:ℂ)) • Pi.single i 1
def Valid (a : ℂ) := a ≠ 0 ∧ ∀t,displacement i a t∈C.Q.domain
theorem exists_valid : ∃ a,Valid C i a := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (C.Q.isOpen.mem_nhds C.Q.origin)
  let a := r / 2
  have ha : 0<a := half_pos hr
  refine ⟨(a:ℂ),Complex.ofReal_ne_zero.mpr ha.ne',fun t => h ?_⟩
  rw [Metric.mem_ball,dist_zero_right,displacement,norm_smul,Pi.norm_single,norm_one,mul_one,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg ha.le,Complex.norm_real,Real.norm_of_nonneg t.prop.1]
  exact (mul_le_of_le_one_right ha.le t.prop.2).trans_lt (half_lt_self hr)
variable {a : ℂ} (ha : Valid C i a)
def path : C(Time,Pt K) :=
  ⟨C.place ∘ displacement i a,C.continuous.comp_continuous (by unfold displacement;fun_prop) ha.2⟩
theorem difference (j) (t : Time) :
    path C i ha t (D.x j) - x (D.x j) = (a*(t.val:ℂ)) * (Pi.single i 1 : Space m) j :=
  congrFun (C.left (ha.2 t)) j
def clock : Clock D where
  p := path C i ha
  τ := (D.x i - algebraMap ℂ K (x (D.x i))) * algebraMap ℂ K a⁻¹
  time t := by
    rw [map_mul,map_sub,AlgHom.commutes,AlgHom.commutes,Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,
      difference,Pi.single_eq_same,mul_one,mul_comm a,mul_assoc,mul_inv_cancel₀ ha.1,mul_one]
  axis j := by
    refine ⟨x (D.x j),a*(Pi.single i 1 : Space m) j,fun t => ?_⟩
    linear_combination difference C i ha j t
theorem inside : (clock C i ha).area ⊆ C.region := by
  rintro _ ⟨t,rfl⟩; exact C.image (ha.2 t)
theorem match' (t : Time) : (clock C i ha).p t = (lift C).g (ray (pos (D := D) x) i (a*t.val)) := by
  change C.place _ = C.place ((_+_) - _)
  rw [add_sub_cancel_left]
  rfl
theorem start : (clock C i ha).p 0 = x := by
  rw [match',show ((0:Time).val:ℂ)=0 from rfl,mul_zero,AlgebraicBundleExtension.origin,(lift C).center]
end Window

end SharpPeriods.AlgebraicBundleApproach


end

/-! ## Approach along nonzero coordinate displacements -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleApproach

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
open AlgebraicBundlePeriod
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D)
open AlgebraicBundleExtension
def radius (n : ℕ) : Time :=
  ⟨1/((n:ℝ)+1),by positivity, (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
theorem goes : Tendsto radius atTop (𝓝 0) := tendsto_subtype_rng.mpr tendsto_one_div_add_atTop_nhds_zero_nat
theorem shrinks {a : ℂ} (ha : a ≠ 0) : Tendsto (fun j => a*((radius j).val:ℂ)) atTop (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have ht := (show Continuous (fun i : Time => a*(i.val:ℂ)) by fun_prop).tendsto 0 |>.comp goes
    change Tendsto _ _ (𝓝 (a*0)) at ht
    rwa [mul_zero] at ht
  exact Eventually.of_forall fun j => mul_ne_zero ha (Complex.ofReal_ne_zero.mpr (show 1/((j:ℝ)+1)≠0 by positivity))

theorem approach [Algebra.Smooth ℂ K] (f : Pt K → ℂ)
    (h : ∀ x : Pt K,∃ O∈𝓝 x,∀ P : Clock D,P.p 0=x → P.area⊆O →
      Encoded S E P.p → ContinuousAt (f ∘ P.p) 0) : Approach D.x f := by
  intro x i
  obtain ⟨O,ho,he⟩ := h x
  obtain ⟨W,hw,hw',hx⟩ := mem_nhds_iff.mp ho
  obtain ⟨C,hC⟩ := Window.exists_window D x hw' hx
  obtain ⟨a,ha⟩ := Window.exists_valid C i
  let p := Window.clock C i ha
  have ht := Window.inside C i ha
  have hu := Window.start C i ha
  have hc := he p hu (ht.trans (hC.trans hw)) (Segment.encoded S E p C ht)
  refine ⟨Window.lift C,_,shrinks ha.1,?_⟩
  have e := hc.tendsto.comp goes
  change Tendsto (fun j => f (p.p (radius j))) _ (𝓝 (f (p.p 0))) at e
  rw [hu] at e
  exact e.congr' (Eventually.of_forall fun n => congrArg f (Window.match' C i ha _))

end SharpPeriods.AlgebraicBundleApproach
