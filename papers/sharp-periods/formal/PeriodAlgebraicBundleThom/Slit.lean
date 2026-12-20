module

public import PeriodAlgebraicBundleThom.Division

@[expose] public section

/-! # The regular correction of a logarithmic pole -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleThom

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleLog
variable (X : Sheet ℂ R (Option I)) (a : ℂ) (E : Emb R)
variable {X a} (T : Tube.Chart (tubeMap X a))

variable (c b : Form I R)
theorem normal (z : (P X a).relative.Z) (h : (P X a).log c = z.val.2) :
    ∃ b : Form I R, X.param a • b = Forms.d X.frame c ∧ z.val.1 = (0,-b) := by
  let p := P X a
  have e : p.map.f z.val.1 = -p.log (Forms.d X.frame c) := by
    rw [p.map.balance,← h,p.d_log]
  have ha : p.log (Forms.d X.frame c) ∈ p.map.f.range := Submodule.neg_mem_iff _ |>.mp ⟨z.val.1,e⟩
  have hb := (p.extends_iff _).mp ha
  obtain ⟨v,hv⟩ := (X.exact a).ge hb
  change Form I R at v
  rw [X.times_apply] at hv
  refine ⟨v,hv,p.mono ?_⟩
  rw [e,← hv,p.cancel_log,← map_neg]
  exact congrArg _ (Prod.ext (neg_zero : -(0 : Form I R) = 0) rfl)

abbrev Dir := Analytic.directions X T.isOpen
abbrev tube := hol E X T.isOpen
def context : Tubular.Context (frame E) (tubeMap X a) :=
  ⟨T,(local_tube X a).continuous,full E,described_central E X a⟩

abbrev shift := Clear.lift (G T) I
abbrev back := Clear.lift (retract T) I
abbrev regular := Forms.lift (I := I) (difference T)
abbrev sMul {L J : Type} [CommRing L] : SMul L (Form J L) := inferInstance
local instance : SMul (A T) (Form I (A T)) := sMul
theorem divided_eq : U T • regular T c = shift T c - back T c :=
  Subtype.ext <| funext fun _ => identity T _
theorem cancel_array (u v : Form I (A T)) (h : U T • u = U T • v) : u = v :=
  Subtype.ext <| funext fun i => cancel T _ _ (congrArg (fun r : Form I (A T) => r.val i) h)

theorem shift_d : (Dir T).d (shift T c) = shift T (Forms.d X.frame c) :=
  Forms.chain _ _ _ (fun i => AlgebraicBundleSheet.derivative X _ (some i)) _
theorem back_d : (Dir T).d (back T c) = back T (Forms.d X.frame c) :=
  Forms.chain _ _ _ (fun i v => (derivative_r T v (some i)).trans (ite_eq_right (Option.some_ne_none _))) _
theorem back_flow : (Dir T).flow (back T c) = 0 :=
  Subtype.ext <| funext fun i => (derivative_r T (c.val i) none).trans (ite_eq_left rfl)
theorem U_const (i : I) : ((Dir T).frame (some i)).op (U T) = 0 :=
  (AlgebraicBundleSheet.derivative X _ _ _).trans (by rw [X.vertical,map_zero])

variable (hb : X.param a • b = Forms.d X.frame c)
include hb in
theorem back_closed : (Dir T).d (back T c) = 0 := by
  rw [back_d,← hb,back,Clear.smul,ru,zero_smul]

include hb in
theorem regular_d : (Dir T).d (regular T c) = shift T b := by
  apply cancel_array T
  rw [← (Dir T).constant _ _ (U_const T),divided_eq]
  refine (map_sub (Dir T).d (shift T c) (back T c)).trans ?_
  rw [back_closed T c b hb,shift_d,← hb]
  exact (sub_zero (shift T (X.param a • b))).trans (Clear.smul _ _ _)

def corrected := (tube E T).pairing (0,regular T c)
def zeroSection := (tube E T).pairing (back T c,0)

include hb in
theorem closed : (cochains E T.U).d (zeroSection E T c) = 0 := by
  rw [zeroSection,Model.deriv]
  change (tube E T).pairing ((Dir T).d (back T c), (Dir T).flow (back T c) - (Dir T).d 0) = 0
  rw [back_closed T c b hb,back_flow,map_zero]
  have e : ((0,0-0) : Pair I (A T)) = 0 := Prod.ext rfl (sub_zero (0 : Form I (A T)))
  exact (congrArg (tube E T).pairing e).trans (map_zero _)

include hb in
theorem correction : (cochains E T.U).d (corrected E T c) =
    (context E T).onTube.f ((joined E X univ).f (0,-b)) := by
  rw [corrected,Model.deriv]
  change (tube E T).pairing ((Dir T).d 0,(Dir T).flow 0 - (Dir T).d (regular T c)) = _
  rw [regular_d T c b hb,map_zero,map_zero]
  have e : (0 : Form I (A T)) - shift T b = shift T (-b) := (zero_sub (shift T b)).trans (map_neg (shift T) b).symm
  refine (congrArg (fun v => (tube E T).pairing (0,v)) e).trans ?_
  symm
  apply Model.agree
  intro z
  exact Prod.ext ((map_zero (Clear.lift z.val I)).trans (map_zero ((tube E T).spot z)).symm) rfl

theorem central_value : (slice E X a T.contains).f (zeroSection E T c) =
    (integrate (embedFiber X a) (X.fiber a) univ).f ((X.restrict a).f c) := by
  apply Model.center
  intro z
  let v : T.U := ⟨pre (X.cut a) z,T.contains (inside _ _ (mem_univ _))⟩
  have e := center_fixed T v (inside _ _ (mem_univ _))
  exact Subtype.ext <| funext fun i => congrArg (fun t : T.U => t.val (c.val i)) e

end SharpPeriods.AlgebraicBundleThom


end

/-! ## Restriction of analytic coefficients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleThom

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleLog
variable (X : Sheet ℂ R (Option I)) (a : ℂ) (E : Emb R)
variable {V W : Set (Pt R)} (hv : IsOpen V) (hw : IsOpen W) (h : W ⊆ V)
abbrev Coeff := (region X hv).Scalar
abbrev H := Analytic.directions X hv
def incl (x : W) : V := ⟨x.val,h x.property⟩
theorem cts : Continuous (incl h) := continuous_subtype_val.subtype_mk _
def trim : Coeff X hv →ₐ[ℂ] Coeff X hw where
  toFun f := ⟨f.val ∘ incl h,fun x => by
    have e := (region X hv).models f (incl h x)
    exact ⟨_,e.1,(cts h).continuousAt.tendsto.eventually e.2⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
abbrev t := Clear.lift (trim X hv hw h) I
abbrev t₂ := (t X hv hw h).prodMap (t X hv hw h)
theorem trim_eq (f : Coeff X hv) (i) : ((H X hw).frame i).op (trim X hv hw h f) =
    trim X hv hw h (((H X hv).frame i).op f) := by
  apply Subtype.ext;funext x
  let y := incl h x
  have e := (region X hv).models f y
  have he : (region X hw).Models (trim X hv hw h f).val x ((region X hv).model f y) :=
    ⟨e.1,(cts h).continuousAt.tendsto.eventually e.2⟩
  exact (region X hw).partial_eq he i

theorem trim_d (w : Form I (Coeff X hv)) : (H X hw).d (t X hv hw h w) = t X hv hw h ((H X hv).d w) :=
  Forms.chain _ _ _ (fun j f => trim_eq X hv hw h f (some j)) w
theorem trim_flow (w : Form I (Coeff X hv)) : (H X hw).flow (t X hv hw h w) = t X hv hw h ((H X hv).flow w) :=
  Subtype.ext <| funext fun _ => trim_eq X hv hw h _ none

theorem trim_pair (v : Pair I (Coeff X hv)) :
    (cut E h).f ((hol E X hv).pairing v) = (hol E X hw).pairing (t₂ X hv hw h v) :=
  (hol E X hv).agree (hol E X hw) _ _ h fun _ => rfl

end SharpPeriods.AlgebraicBundleThom


end

/-! ## Logarithmic primitives in a slit region -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleThom

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleLog
variable (X : Sheet ℂ R (Option I)) (a : ℂ) (E : Emb R)
variable {V : Set (Pt R)} (ho : IsOpen V) (q : ℂ)
def Admits := ∀ x ∈ V, q * (tubeMap X a x).1 ∈ Complex.slitPlane
variable (h : Admits X a (V := V) q)
def logarithm : Coeff X ho := ⟨fun z => Complex.log (q * (tubeMap X a z.val).1),
  fun z => ⟨fun v => Complex.log (q * transverse a v),
  (analyticAt_clog (h z.val z.property)).comp (f := fun v : Vec (Option I) => q * transverse a v)
    (analyticAt_const.mul (transverse_analytic _)),EventuallyEq.rfl⟩⟩

theorem dlog {z : ℂ} (h : z ∈ Complex.slitPlane) : HasDerivAt Complex.log z⁻¹ z := by
  have hn := Complex.slitPlane_ne_zero h
  have hf := (analyticAt_clog h).differentiableAt.hasDerivAt
  have hz : Complex.exp ∘ Complex.log =ᶠ[𝓝 z] id :=
    (eventually_ne_nhds hn).mono fun _ e => Complex.exp_log e
  have he := (((Complex.hasDerivAt_exp _).comp z hf).congr_of_eventuallyEq hz.symm).unique (hasDerivAt_id _)
  rw [Complex.exp_log hn] at he
  exact hf.congr_deriv (eq_inv_of_mul_eq_one_right he)

theorem gradient (z : V) (i : Option I) :
    (((H X ho).frame i).op (logarithm X a ho q h)).val z =
      if i = none then (tubeMap X a z.val).1⁻¹ else 0 := by
  let t := (region X ho).q z
  have hx : q * transverse a t ∈ Complex.slitPlane := h z.val z.property
  have ne : q ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hx)
  have eq : (region X ho).Models (logarithm X a ho q h).val z (fun v => Complex.log (q * transverse a v)) :=
    ⟨(analyticAt_clog hx).comp (f := fun v : Vec (Option I) => q * transverse a v)
      (analyticAt_const.mul (transverse_analytic _)),EventuallyEq.rfl⟩
  refine ((region X ho).partial_eq eq i).trans ?_
  have e := (dlog hx).comp_hasFDerivAt t (((hasFDerivAt_apply (𝕜 := ℂ) none t).sub_const a).const_mul q)
  change fderiv ℂ (Complex.log ∘ (fun v : Vec (Option I) => q * (v none - a))) t _ =
    if i=none then (t none - a)⁻¹ else 0
  rw [e.fderiv]
  cases i <;> simp [mul_inv_rev,ne]

theorem constant (i : I) : ((H X ho).frame (some i)).op (logarithm X a ho q h) = 0 :=
  Subtype.ext <| funext fun z => (gradient X a ho q h z _).trans (ite_eq_right (Option.some_ne_none _))

variable {X a} (T : Tube.Chart (tubeMap X a))
omit [Fintype I] in
theorem plus : Admits X a (V := T.sector Tube.slitPlus) (-1) := by
  intro x hx
  rcases hx.2 with e | e
  · right;simpa using e
  left;simpa using e
omit [Fintype I] in
theorem minus : Admits X a (V := T.sector Tube.slitMinus) 1 := by
  intro x hx
  rw [one_mul]
  exact hx.2.symm
abbrev πi : ℂ := Real.pi * Complex.I
theorem upper {z : ℂ} (h : z ∈ Tube.upper) : Complex.log (-1*z) - Complex.log (1*z) = -πi := by
  rw [one_mul,neg_one_mul,Complex.log,Complex.log,Complex.arg_neg_eq_arg_sub_pi_of_im_pos h,norm_neg]
  push_cast
  unfold πi
  ring
theorem lower {z : ℂ} (h : z ∈ Tube.lower) : Complex.log (-1*z) - Complex.log (1*z) = πi := by
  rw [one_mul,neg_one_mul,Complex.log,Complex.log,Complex.arg_neg_eq_arg_add_pi_of_im_neg h,norm_neg]
  push_cast
  unfold πi
  ring

end SharpPeriods.AlgebraicBundleThom


end

/-! ## Sector primitives for the corrected form -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleThom

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
open AlgebraicBundleLog
variable (X : Sheet ℂ R (Option I)) (a : ℂ) (E : Emb R)
variable {X a} (T : Tube.Chart (tubeMap X a))

variable {V : Set (Pt R)} (ho : IsOpen V) (e : V ⊆ T.U) (o : V ⊆ outer X a)
    (q : ℂ) (h : Admits X a (V := V) q) (c b : Form I R)
    (hb : X.param a • b = Forms.d X.frame c)

abbrev smz {L J : Type} [CommRing L] : SMulZeroClass L (Form J L) := inferInstance
local instance : SMulZeroClass (Coeff X ho) (Form I (Coeff X ho)) := smz
local instance : SMul (Coeff X ho) (Form I (Coeff X ho)) := sMul
abbrev pullback := t X T.isOpen ho e (back T c)
def branch : Pair I (Coeff X ho) := (logarithm X a ho q h • pullback T ho e c,0)
def primitive := (hol E X ho).pairing (branch T ho e q h c)
abbrev reciprocal := ((H X ho).frame none).op (logarithm X a ho q h)

include hb in
theorem branch_diff : (H X ho).diff (branch T ho e q h c) =
    (0,reciprocal ho q h • pullback T ho e c) := by
  let y := pullback T ho e c
  let u := logarithm X a ho q h
  have h₁ : (H X ho).d y = 0 := (trim_d X T.isOpen ho e _).trans
    ((congrArg (t X T.isOpen ho e) (back_closed T c b hb)).trans (map_zero _))
  have h₂ : (H X ho).flow y = 0 := (trim_flow X T.isOpen ho e _).trans
    ((congrArg (t X T.isOpen ho e) (back_flow T c)).trans (map_zero _))
  apply Prod.ext
  · change (H X ho).d (u • y) = 0
    rw [(H X ho).constant _ _ (constant X a ho q h),h₁,smul_zero]
  change (H X ho).flow (u • y) - (H X ho).d 0 = _
  rw [(H X ho).product,h₂,smul_zero,add_zero,map_zero]
  exact sub_zero (reciprocal ho q h • y)

theorem inverse (x : outer X a) :
    (localized X a (P X a).inv).val x = (tubeMap X a x.val).1⁻¹ := by
  have hh := congrArg (localized X a) (P X a).uinv
  rw [map_mul,map_one] at hh
  have e := congrArg (fun w : (O X a).Scalar => w.val x) hh
  have hu : (localized X a (P X a).u).val x = (tubeMap X a x.val).1 := by
    rw [Puncture.u,extends']
    change x.val (X.param a) = x.val X.t - a
    simp [Sheet.param]
  apply eq_inv_of_mul_eq_one_right
  rw [← hu]; exact e

theorem log_pole (w : R) (x : V) :
    (reciprocal ho q h).val x * (retract T w).val (incl e x) + (divide T w).val (incl e x) =
    (localized X a ((P X a).inv * (P X a).f w)).val (incl o x) := by
  have he := congrArg (fun k : A T => k.val (incl e x)) (identity T w)
  let z := (tubeMap X a x.val).1
  have ne : z ≠ 0 := o x.property
  have hu : (U T).val (incl e x) = z := value_U T _
  have hr : (reciprocal ho q h).val x = z⁻¹ := (gradient X a ho q h x none).trans (ite_eq_left rfl)
  rw [hr,map_mul,extends']
  change _ = (localized X a (P X a).inv).val (incl o x) * x.val w
  rw [inverse]
  change _ = z⁻¹ * x.val w
  change (U T).val (incl e x) * _ = x.val w - (retract T w).val (incl e x) at he
  rw [hu] at he
  rw [← (eq_sub_iff_add_eq.mp he),mul_add,← mul_assoc,inv_mul_cancel₀ ne,one_mul,add_comm]

include hb in
theorem equation : (cochains E V).d (primitive E T ho e q h c) =
    (cut E o).f ((outsideMap X a E).f ((P X a).log c)) - (cut E e).f (corrected E T c) := by
  apply eq_sub_iff_add_eq.mpr
  change (cochains E V).d ((hol E X ho).pairing _) + (cut E e).f ((hol E X T.isOpen).pairing _) =
    (cut E o).f ((hol E X (outer_open X a)).pairing _)
  rw [Model.deriv,trim_pair X E _ ho e,trim_pair X E _ ho o,← map_add]
  have he : (H X ho).diff (branch T ho e q h c) + t₂ X T.isOpen ho e (0,regular T c) =
      t₂ X (outer_open X a) ho o (pack X a ((P X a).log c)) := by
    rw [branch_diff T ho e q h c b hb,Puncture.log_eq,Puncture.pole_eq,pow_one]
    apply Prod.ext
    · change 0 + t X T.isOpen ho e 0 = t X (outer_open X a) ho o (l X a 0)
      rw [map_zero,map_zero,map_zero,zero_add]
    exact Subtype.ext <| funext fun i => Subtype.ext <| funext fun x => log_pole T ho e o q h (c.val i) x
  exact congrArg (hol E X ho).pairing he

end SharpPeriods.AlgebraicBundleThom
