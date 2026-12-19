module

public import PeriodSmoothBase.Equations
public import PeriodVariation.Chart
public import PeriodGeometry.LocalDisc

@[expose] public section

/-! # Coordinates of complex points in any finite presentation -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase.Equations

variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} (Q : Equations K n)
    (t : Fin n → K) (p : K →ₐ[ℂ] ℂ)

def gen := fun j => Q.morphism (MvPolynomial.X j)

def atChar : Space (n+Q.a) := p ∘ Q.gen

theorem eval_char (a : AffineRings.P (n+Q.a)) : val a (Q.atChar p) = p (Q.morphism a) := by
  have h : MvPolynomial.aeval (Q.atChar p) = p.comp Q.morphism := by
    exact MvPolynomial.algHom_ext fun j => MvPolynomial.aeval_X _ _
  exact DFunLike.congr_fun h a

theorem repr_char (b : K) : val (Q.repr b) (Q.atChar p) = p b :=
  (Q.eval_char p _).trans (congrArg p (Q.affine.lift_eq b))

def solves (x : Space (n+Q.a)) := ∀ i, val (Q.equation i) x = 0

theorem char_solves : Q.solves (Q.atChar p) := by
  intro i
  rw [eval_char,rel,map_zero]

theorem maps : Q.map t (Q.atChar p) = Fin.append (p ∘ t) 0 := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [map,system,Fin.append_left,repr_char,comp_apply]
  | right i => simp only [map,system,Fin.append_right,eval_char,rel,map_zero,Pi.zero_apply]

theorem exists_char {x : Space (n+Q.a)} (hx : Q.solves x) : ∃ p, Q.atChar p = x := by
  have h : RingHom.ker Q.morphism.toRingHom ≤ RingHom.ker (MvPolynomial.aeval x).toRingHom := by
    rw [← Q.spans,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hx i
  refine ⟨AlgHom.liftOfSurjective Q.morphism Q.onto (MvPolynomial.aeval x) h,funext fun i => ?_⟩
  exact (AlgHom.liftOfSurjective_apply _ _ _ _ _).trans (MvPolynomial.aeval_X _ _)

theorem equations {x : Space (n+Q.a)} {y : Space n} (he : Q.map t x = Fin.append y 0) :
    ∃ p, Q.atChar p = x ∧ (p ∘ t : Space n) = y := by
  have hs : Q.solves x := fun i => by
    simpa only [map,system,Fin.append_right,Pi.zero_apply] using congrFun he (Fin.natAdd n i)
  obtain ⟨p,rfl⟩ := Q.exists_char hs
  rw [Q.maps] at he
  exact ⟨p,rfl,funext fun i => by simpa only [Fin.append_left] using congrFun he (i.castAdd Q.a)⟩

variable (B : Affine K)

def encodePoint (x : Space (n+Q.a)) := AffineRings.encode (fun i => val (Q.repr (B.gen i)) x)

theorem encode_char : Q.encodePoint B (Q.atChar p) = B.store p :=
  congrArg AffineRings.encode (funext fun _ => Q.repr_char p _)

theorem position_store : Sheet.position B t (B.store p) = p ∘ t :=
  funext fun _ => B.value_store _ _

theorem char_position : Sheet.position B Q.gen (B.store p) = Q.atChar p :=
  position_store Q.gen p B

theorem continuous_encodePoint : Continuous (Q.encodePoint B) := by
  apply continuous_pi
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [encodePoint,AffineRings.encode,Fin.append_left]
    exact Complex.continuous_re.comp (continuous_iff_continuousAt.mpr (fun x => (poly_analytic _ x).continuousAt))
  | right i =>
    simp only [encodePoint,AffineRings.encode,Fin.append_right]
    exact Complex.continuous_im.comp (continuous_iff_continuousAt.mpr (fun x => (poly_analytic _ x).continuousAt))

end SharpPeriods.Variation.SmoothBase.Equations


end

/-! # Semialgebraic and analytic neighborhoods in the smooth base -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase

open Metric
open scoped ContDiff

variable {m n a : ℕ}

theorem described_dist {f : RealSpace m → ℂ} (h : CPoly f) (c : ℂ) (r : ℝ) (hr : 0 < r) :
    Described (fun x => dist (f x) c < r) := by
  have u := h.real.sub (Poly.const c.re)
  have v := h.imag.sub (Poly.const c.im)
  have h' := (Poly.const (r^2)).le ((u.mul u).add (v.mul v))
  refine h'.neg.of_iff fun x => ?_
  simp only [not_le,dist_eq_norm]
  rw [← sq_lt_sq₀ (norm_nonneg _) hr.le,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]

theorem described_ball {K : Type} [CommRing K] [Algebra ℂ K] (B : Affine K) (t : Fin m → K)
    (w : Space m) (r : ℝ) (hr : 0 < r) : Described (fun x => Sheet.position B t x ∈ ball w r) :=
  (Described.all fun i => described_dist (B.polynomial (t i)) (w i) r hr).of_iff
    (fun _ => (dist_pi_lt_iff hr).symm)

theorem stable_ball (i : Fin m) {r : ℝ} (hr : 0 < r) : Horizontal.Stable i (ball 0 r) := by
  intro x hx z hz
  simp only [mem_ball,dist_zero_right,pi_norm_lt_iff hr] at hx ⊢
  intro j
  by_cases h : j = i
  · subst j
    rw [Horizontal.ray_eval,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hz.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans_lt (hx i)
  simpa [Horizontal.ray_off _ _ _ h] using hx j

def pad (a : ℕ) (x : Space n) : Space (n+a) := Fin.append x 0

theorem analytic_pad (a : ℕ) (x : Space n) : AnalyticAt ℂ (pad a) x := by
  refine analyticAt_pi_iff.mpr fun i => ?_
  cases i using Fin.addCases with
  | left i => simpa only [pad,Fin.append_left] using Horizontal.proj_analytic i x
  | right i => simp only [pad,Fin.append_right]; exact analyticAt_const

variable {F : Space (n+a) → Space (n+a)} {p : Space (n+a)} {V : Set (Space (n+a))}

theorem inverse (hp : AnalyticAt ℂ F p) (hi : Injective (fderiv ℂ F p))
    (hz : F p = pad a 0) (hv : V ∈ 𝓝 p) :
    ∃ r R : ℝ, 0 < r ∧ 0 < R ∧ ball p R ⊆ V ∧ ∃ g : Space n → Space (n+a),
      g 0 = p ∧ AnalyticOnNhd ℂ g (ball 0 r) ∧ MapsTo g (ball 0 r) (ball p R) ∧
      (∀ x ∈ ball 0 r, F (g x) = pad a x) ∧ (∀ y ∈ ball p R, ∀ x, F y = pad a x → g x = y) := by
  let e := (LinearEquiv.ofInjectiveEndo (fderiv ℂ F p).toLinearMap hi).toContinuousLinearEquiv
  have he : (e : Space (n+a) →L[ℂ] Space (n+a)) = fderiv ℂ F p := by ext; rfl
  have hf : HasFDerivAt F (e : Space (n+a) →L[ℂ] Space (n+a)) p := by
    rw [he]
    exact hp.differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ ω F p := hp.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let f := hc.localInverse hf hn
  have hl : ∀ᶠ y in 𝓝 p, f (F y) = y := (hc.hasStrictFDerivAt' hf hn).eventually_left_inverse
  have hh : ∀ᶠ y in 𝓝 (F p), F (f y) = y := (hc.hasStrictFDerivAt' hf hn).eventually_right_inverse
  obtain ⟨R,hR,h₁⟩ := Metric.mem_nhds_iff.mp (inter_mem hv hl)
  let g := f ∘ pad a
  have h₀ : g 0 = p := (congrArg f hz.symm).trans hl.self_of_nhds
  have ha : AnalyticAt ℂ g 0 := (hz ▸ (hc.to_localInverse hf hn).analyticAt).comp (analytic_pad _ _)
  have he₁ := ha.continuousAt (show ball p R ∈ 𝓝 (g 0) by rw [h₀];exact ball_mem_nhds _ hR)
  have he₂ := (analytic_pad a (0:Space n)).continuousAt (hz ▸ hh)
  obtain ⟨r,hr,h₂⟩ := Metric.mem_nhds_iff.mp (inter_mem ha.eventually_analyticAt (inter_mem he₁ he₂))
  exact ⟨r,R,hr,hR,fun _ h => (h₁ h).1,g,h₀,fun _ h => (h₂ h).1,
    fun _ h => (h₂ h).2.1,fun _ h => (h₂ h).2.2,fun _ h _ ht => (congrArg f ht.symm).trans (h₁ h).2⟩

end SharpPeriods.Variation.SmoothBase


end

/-! # Semialgebraic analytic coordinates at every point of a smooth base -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase.Equations

open Metric
variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} (Q : Equations K n)
    (B : Affine K) {t : Fin n → K} {d : Fin n → Derivation ℂ K K} (hc : Coordinates t d)
    (p : K →ₐ[ℂ] ℂ) (hp : ∀ i, p (t i) = 0)

include Q hc hp in
theorem at_point {W : Set B.Ambient} (hW : W ∈ 𝓝[B.locus ⊥] (B.store p)) :
    ∃ C : Chart B t, C.point 0 = B.store p ∧ C.region ⊆ W ∧
      ∀ y ∈ C.region, C.region ∈ 𝓝[B.locus ⊥] y := by
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hW
  let x := Q.atChar p
  have h₀ : Q.map t x = pad Q.a 0 := by
    rw [Q.maps]
    exact congrArg (pad Q.a) (funext hp)
  have h' : (Q.encodePoint B) ⁻¹' V ∈ 𝓝 x := (Q.continuous_encodePoint B).continuousAt
    (show V ∈ 𝓝 (Q.encodePoint B x) by rw [Q.encode_char];exact hV)
  obtain ⟨r,R,hr,hR,hVR,g,hx,hg,hgR,he,hu⟩ := inverse (Q.analytic t x) (Q.separates t hc x (Q.char_solves p)) h₀ h'
  let D : Set (Space n) := ball 0 r
  let S := Sheet.position B Q.gen
  let T := Sheet.position B t
  let P := Q.encodePoint B ∘ g
  let U := B.locus ⊥ ∩ (S ⁻¹' ball x R ∩ T ⁻¹' D)
  have him (y) (hy : y ∈ D) : ∃ b, P y = B.store b ∧ Q.atChar b = g y ∧ b ∘ t = y := by
    obtain ⟨b,hb,hT⟩ := Q.equations t (he y hy)
    exact ⟨b,(congrArg (Q.encodePoint B) hb.symm).trans (Q.encode_char b B),hb,hT⟩
  have hin (y) (hy : y ∈ D) : P y ∈ U ∧ T (P y) = y := by
    obtain ⟨b,hb,h1,h2⟩ := him y hy
    have ht : T (P y) = y := (congrArg T hb).trans ((position_store t b B).trans h2)
    refine ⟨⟨hb.symm ▸ B.store_mem bot_le,?_,show T (P y) ∈ D from ht.symm ▸ hy⟩,ht⟩
    change S (P y) ∈ ball x R
    rw [hb,show S _ = _ from Q.char_position b B,h1]
    exact hgR hy
  have hout (s) (hs : s ∈ U) : P (T s) = s := by
    let b := B.point hs.1
    have hb : B.store b = s := B.store_point hs.1
    have hS : Q.atChar b ∈ ball x R := by
      rw [← Q.char_position b B,hb]
      exact hs.2.1
    have ht : Q.map t (Q.atChar b) = pad Q.a (T s) := by
      rw [Q.maps,← position_store t b B,hb]
      rfl
    exact (congrArg (Q.encodePoint B) (hu _ hS _ ht)).trans ((Q.encode_char b B).trans hb)
  have hA (a : K) : AnalyticOnNhd ℂ (B.value a ∘ P) D := by
    refine AnalyticOnNhd.congr isOpen_ball (f:=val (Q.repr a) ∘ g)
      (fun y hy => (poly_analytic _ _).comp (hg y hy)) fun y hy => ?_
    obtain ⟨b,hb,h₁,_⟩ := him y hy
    simp only [comp_apply,hb,← h₁,Q.repr_char,B.value_store]
  let C : Chart B t := {
    region := U, domain := D, point := P, origin := mem_ball_self hr
    isOpen := isOpen_ball, stable := fun i => stable_ball i hr
    described := (B.described ⊥).both ((described_ball B Q.gen x R hR).both (described_ball B t 0 r hr))
    locus := inter_subset_left
    continuous := (Q.continuous_encodePoint B).comp_continuousOn hg.continuousOn
    analytic := hA, into := fun _ h => (hin _ h).1, onto := fun _ h => h.2.2
    left := fun _ h => (hin _ h).2, right := hout }
  refine ⟨C,(congrArg (Q.encodePoint B) hx).trans (Q.encode_char p B),fun s hs => ?_,fun y hy => ?_⟩
  · refine hsub ⟨?_,hs.1⟩
    rw [← hout s hs]
    exact hVR (hgR hs.2.2)
  exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    (inter_mem ((Sheet.smooth_position B Q.gen).continuous.continuousAt (isOpen_ball.mem_nhds hy.2.1))
      ((Sheet.smooth_position B t).continuous.continuousAt (isOpen_ball.mem_nhds hy.2.2))))

end SharpPeriods.Variation.SmoothBase.Equations
