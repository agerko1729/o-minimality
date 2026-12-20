module

public import PeriodAlgebraicBundleStokes
public import PeriodAlgebraicBundleLog
public import PeriodTubular
public import PeriodTubeDivision

@[expose] public section

/-! # Analytic integration of a localized coordinate ring -/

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
abbrev Y := X.away (X.param a)
abbrev S := Localization.Away (X.param a)
abbrev P := openAt X a
abbrev O := region X (outer_open X a)
abbrev F := hol E X (outer_open X a)
abbrev fromRing := algebraic X (outer_open X a)

theorem unit (f : (O X a).Scalar) (h : ∀ x, f.val x ≠ 0) : IsUnit f := by
  let u : (O X a).Scalar := ⟨fun x => (f.val x)⁻¹,fun x => by
    let m := (O X a).models f x
    exact ⟨fun z => ((O X a).model f x z)⁻¹,m.1.inv (m.value ▸ h x),m.2.mono fun _ e => congrArg Inv.inv e⟩⟩
  exact isUnit_iff_exists_inv.mpr ⟨u,Subtype.ext (funext fun x => mul_inv_cancel₀ (h x))⟩

theorem invertible : IsUnit (fromRing X a (X.param a)) := unit _ _ _ fun z =>
  show z.val ∈ AffineRings.basic (X.param a) from (outer_eq X a).symm ▸ z.property

def localized : S X a →ₐ[ℂ] (O X a).Scalar := IsLocalization.Away.liftAlgHom _ (invertible X a)
theorem extends' (v : R) : localized X a ((P X a).f v) = fromRing X a v := IsLocalization.Away.lift_eq _ (invertible X a) v

theorem derivative (i) (b : S X a) :
    ((O X a).field i).op (localized X a b) = localized X a (((Y X a).frame.frame i).op b) := by
  let V := Spread.Cross.fromTarget (localized X a).toRingHom ((O X a).field i)
  have hb (b : ℂ) : V.op (algebraMap ℂ (S X a) b) = 0 := by
    change ((O X a).field _).op (localized X a _) = 0
    rw [AlgHom.commutes]; exact (O X a).base i b
  have he (j) : V.op ((Y X a).frame.x j) = if i=j then 1 else 0 := by
    change ((O X a).field i).op (localized X a ((P X a).f (X.frame.x j))) = _
    rw [extends']
    have eq := (O X a).dual i j
    by_cases e : i=j
    · rw [ite_eq_left e] at eq ⊢; exact eq
    rw [ite_eq_right e] at eq ⊢; exact eq
  have eq := (Y X a).frame.chain V hb b
  simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at eq
  exact eq

abbrev l := Clear.lift (localized X a) I
abbrev pack := (l X a).prodMap (l X a)
def outsideMap : Map (whole (Y X a)) (cochains E (outer X a)) where
  f := (F X a E).pairing.comp (pack X a)
  chain v := by
    have he (w : Form I (S X a)) : (F X a E).P.d (l X a w) = l X a (Forms.d (Y X a).frame w) :=
      Forms.chain _ _ _ (fun i => derivative X a (some i)) w
    have hf (w : Form I (S X a)) : (F X a E).P.flow (l X a w) = l X a (Forms.flow (Y X a).frame w) :=
      Subtype.ext (funext fun _ => derivative X a none _)
    refine ((F X a E).deriv _).trans (congrArg _ (Prod.ext (he v.1) ?_))
    let b : Form I (S X a) := v.1
    let c : Form I (S X a) := v.2
    change (F X a E).P.flow (l X a b) - (F X a E).P.d (l X a c) = l X a (Forms.flow _ b - Forms.d _ c)
    rw [hf,he,map_sub]

abbrev top := Tubular.restriction (frame E) (tubeMap X a)
theorem square : Map.Commutes (P X a).map (top X a E) (joined E X univ) (outsideMap X a E) := by
  intro v; symm
  apply Model.agree
  intro z
  have eq (b : Form I R) : Clear.lift z.val I b = (F X a E).spot z (l X a ((P X a).r b)) := by
    exact Subtype.ext (funext fun i => congrArg (fun t : (O X a).Scalar => t.val z) (extends' X a (b.val i)).symm)
  exact Prod.ext (eq v.1) (eq v.2)

theorem evaluation (z : Pt (S X a)) :
    ((O X a).atPoint ⟨pre (P X a).f z,outside X a (mem_univ _)⟩).comp (localized X a) = z := by
  apply IsLocalization.algHom_ext (Submonoid.powers (X.param a))
  ext v
  exact congrArg (fun t : (O X a).Scalar => t.val ⟨pre (P X a).f z,outside X a (mem_univ _)⟩) (extends' X a v)

theorem agrees (v) : (puncture X E a).f ((outsideMap X a E).f v) = (joined (punctured X a) (Y X a) univ).f v := by
  let B := AlgebraicBundleStokes.ordinary (punctured X a) (Y X a) univ
  apply (F X a E).arrow B _ _ (P X a).toArrow (outside X a)
  intro z
  apply Alt.split_injective (Cartan.unit_two ℂ ℂ)
  refine ((F X a E).seen _ _).trans (Eq.trans ?_ (B.seen v z).symm)
  have eq (b : Form I (S X a)) : (F X a E).spot ⟨pre (P X a).f z.val,outside X a z.property⟩ (l X a b) =
      B.spot z b := Subtype.ext (funext fun i => DFunLike.congr_fun (evaluation X a z.val) (b.val i))
  exact Prod.ext (eq _) (eq _)

theorem bijective (h : Compared (punctured X a) (Y X a)) : Bijective (outsideMap X a E).h := by
  have eq : ⇑(puncture X E a).h ∘ ⇑(outsideMap X a E).h = ⇑(joined (punctured X a) (Y X a) univ).h := by
    funext v
    obtain ⟨x,rfl⟩ := (whole (Y X a)).onto v
    exact congrArg _ (Subtype.ext (agrees X a E x.val))
  have hh := (joined_iff _ _).mpr h
  rw [← eq] at hh
  exact ⟨hh.1.of_comp,fun v => let ⟨x,hx⟩ := hh.2 ((puncture X E a).h v); ⟨x,(puncture_bijective X E a).1 hx⟩⟩

end SharpPeriods.AlgebraicBundleThom


end

/-! ## Holomorphic pullback from the central fiber -/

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
abbrev breakAt := split (I := I) a
def level (v : Vec (Option I)) := (breakAt a).symm (0,(breakAt a v).2)
theorem breaking (v : Vec (Option I)) : AnalyticAt ℂ (breakAt a) v := by
  change AnalyticAt ℂ (fun u : Vec (Option I) => (u none - a, fun i => u (some i))) v
  apply ContDiffAt.analyticAt
  fun_prop
theorem combining (v : ℂ × Vec I) : AnalyticAt ℂ (breakAt a).symm v := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  rintro (_|i)
  · change ContDiffAt ℂ _ (fun u : ℂ × Vec I => u.1 + a) v; fun_prop
  change ContDiffAt ℂ _ (fun u : ℂ × Vec I => u.2 i) v; fun_prop
theorem analytic_level (v : Vec (Option I)) : AnalyticAt ℂ (level a) v := by
  have h : AnalyticAt ℂ (fun u : Vec (Option I) => ((0:ℂ), fun i => u (some i))) v := by
    apply ContDiffAt.analyticAt; fun_prop
  exact (combining a _).comp h

variable {X a} (T : Tube.Chart (tubeMap X a))
abbrev D := region X T.isOpen
abbrev A := (D T).Scalar
abbrev G := algebraic X T.isOpen
abbrev U : A T := G T (X.param a)
def center' (x : T.U) : T.U := ⟨(T.retract x).val,T.contains (T.retract x).property⟩
omit [Fintype I] in
theorem center_cts : Continuous (center' T) :=
  (continuous_subtype_val.comp (continuous_snd.comp T.parameter.continuous)).subtype_mk _
omit [Fintype I] in
theorem center_fixed (x : T.U) (h : x.val ∈ central X a) : center' T x = x :=
  Subtype.ext (congrArg (fun y => y.2.val) (T.center ⟨x.val,h⟩))
theorem value_U (x : T.U) : (U T).val x = (tubeMap X a x.val).1 := by
  change x.val (X.param a) = x.val X.t - a
  simp [Sheet.param]
theorem level_eq (x : T.U) : (D T).q (center' T x) = level a ((D T).q x) := by
  apply (breakAt a).injective
  rw [level,Homeomorph.apply_symm_apply]
  exact Prod.ext (T.retract x).property (congrArg Prod.snd (T.eq x)).symm

def retract : R →ₐ[ℂ] A T where
  toFun v := ⟨fun x => (center' T x).val v,fun x => by
    let m := (D T).model (G T v) (center' T x)
    have h := (D T).models (G T v) (center' T x)
    have he : AnalyticAt ℂ m (level a ((D T).q x)) := (level_eq T x) ▸ h.1
    refine ⟨m ∘ level a,he.comp (analytic_level a _),?_⟩
    filter_upwards [(center_cts T).continuousAt.tendsto.eventually h.2] with y hy
    exact hy.trans (congrArg m (level_eq T y))⟩
  map_one' := Subtype.ext (funext fun x => map_one (center' T x).val)
  map_mul' _ _ := Subtype.ext (funext fun x => map_mul (center' T x).val _ _)
  map_zero' := Subtype.ext (funext fun x => map_zero (center' T x).val)
  map_add' _ _ := Subtype.ext (funext fun x => map_add (center' T x).val _ _)
  commutes' c := Subtype.ext (funext fun x => AlgHom.commutes (center' T x).val c)

theorem rt : retract T X.t = algebraMap ℂ (A T) a :=
  Subtype.ext <| funext fun x => sub_eq_zero.mp (T.retract x).property
theorem ru : retract T (X.param a) = 0 := by rw [Sheet.param,map_sub,rt,AlgHom.commutes,sub_self]
theorem rx (i : I) : retract T (X.frame.x (some i)) = G T (X.frame.x (some i)) :=
  Subtype.ext <| funext fun x => congrFun (level_eq T x) (some i)

theorem derivative_r (v : R) (i : Option I) :
    ((D T).field i).op (retract T v) = if i=none then 0 else retract T ((X.frame.frame i).op v) := by
  let H := Spread.Cross.fromTarget (retract T).toRingHom ((D T).field i)
  have hb (b : ℂ) : H.op (algebraMap ℂ R b) = 0 := by
    change ((D T).field _).op (retract T _) = 0
    rw [AlgHom.commutes]; exact (D T).base i b
  have he (j) : H.op (X.frame.x j) = if i=none then 0 else if i=j then 1 else 0 := by
    cases j with
    | none =>
      change ((D T).field i).op (retract T X.t) = _
      rw [rt]
      have e := (D T).base i a
      split <;> simp_all <;> exact e
    | some j =>
      change ((D T).field i).op (retract T _) = _
      rw [rx]
      have e := (D T).dual i (some j)
      split_ifs <;> simp_all <;> exact e
  have e := X.frame.chain H hb v
  by_cases eq : i=none
  · simp only [he,ite_eq_left eq,zero_mul,Finset.sum_const_zero] at e
    rw [ite_eq_left eq]
    exact e
  simp only [he,ite_eq_right eq,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte] at e
  rw [ite_eq_right eq]
  exact e

end SharpPeriods.AlgebraicBundleThom


end

/-! ## Division by the transverse coordinate -/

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

abbrev transverse (a : ℂ) (q : Vec (Option I)) := q none - a
theorem transverse_analytic (v : Vec (Option I)) : AnalyticAt ℂ (transverse a) v := by
  apply ContDiffAt.analyticAt; unfold transverse; fun_prop

theorem local_division (f : R) (x : T.U) :
    ∃ g : Vec (Option I) → ℂ, AnalyticAt ℂ g ((D T).q x) ∧
      (D T).Models (G T f - retract T f).val x (transverse a * g) := by
  let v := (D T).q x
  let h := (D T).models (G T f - retract T f) x
  by_cases he : transverse a v = 0
  · have hx : x.val ∈ central X a := he
    let m := (D T).model (G T f) x
    have hm := (D T).models (G T f) x
    have hv : breakAt a v = (0,(breakAt a v).2) := Prod.ext he rfl
    have ha : AnalyticAt ℂ (m ∘ (breakAt a).symm) (breakAt a v) := by
      apply AnalyticAt.comp _ (combining a _)
      rw [Homeomorph.symm_apply_apply]; exact hm.1
    obtain ⟨g,hg,hg'⟩ := TubeDivision.lift (hv ▸ ha)
    have hk := (hv.symm ▸ hg : AnalyticAt ℂ g (breakAt a v)).comp (breaking a v)
    refine ⟨g ∘ breakAt a,hk,(transverse_analytic _).mul hk,?_⟩
    have ht : Tendsto (fun z => breakAt a ((D T).q z)) (𝓝 x) (𝓝 (0,(breakAt a v).2)) := by
      rw [← hv]
      exact ((breakAt a).continuous.comp (D T).homeo.continuous).continuousAt.tendsto
    have hs : Tendsto (center' T) (𝓝 x) (𝓝 x) := by
      have hv := (center_cts T).continuousAt (x := x)
      rw [ContinuousAt,center_fixed T x hx] at hv
      exact hv
    filter_upwards [hm.2,hs.eventually hm.2,ht.eventually hg'] with y hy hy' hey
    change (G T f).val y - (G T f).val (center' T y) = _
    rw [hy,hy']
    simp only [comp_apply,Homeomorph.symm_apply_apply] at hey
    simp only [comp_apply,level_eq]
    exact hey.symm
  let g := (D T).model (G T f - retract T f) x / transverse a
  have hg : AnalyticAt ℂ g v := h.1.div (transverse_analytic v) he
  refine ⟨g,hg,(transverse_analytic v).mul hg,?_⟩
  filter_upwards [h.2,(D T).homeo.continuous.continuousAt.tendsto.eventually
    ((transverse_analytic v).continuousAt.eventually_ne he)] with y hy hn
  exact hy.trans (mul_div_cancel₀ _ hn).symm

def divided (f : A T) (x : T.U) :=
  if (U T).val x = 0 then (D T).deriv none f x else f.val x / (U T).val x

theorem determined (f : A T) (x : T.U) (g : Vec (Option I) → ℂ)
    (hg : AnalyticAt ℂ g ((D T).q x)) (h : (D T).Models f.val x (transverse a * g)) :
    divided T f x = g ((D T).q x) := by
  let v := (D T).q x
  have eq : (U T).val x = transverse a v := value_U T x
  unfold divided
  rw [eq]
  split
  · rename_i he
    rw [(D T).deriv_eq h]
    have hd := ((hasFDerivAt_apply (𝕜 := ℂ) none v).sub_const a).mul hg.differentiableAt.hasFDerivAt
    change fderiv ℂ ((fun q : Vec (Option I) => q none - a) * g) v _ = _
    rw [hd.fderiv]
    change v none - a = 0 at he
    simp [he,v]
  rename_i he
  exact (div_eq_iff he).mpr (h.value.trans (mul_comm _ _))

def divide (f : R) : A T :=
  ⟨divided T (G T f - retract T f),fun x => by
    obtain ⟨g,hg,he⟩ := local_division T f x
    refine ⟨g,hg,?_⟩
    filter_upwards [(D T).homeo.continuous.continuousAt.tendsto.eventually hg.eventually_analyticAt,he.near] with y hy hy'
    exact determined T _ y g hy hy'⟩

theorem identity (f : R) : U T * divide T f = G T f - retract T f := by
  apply Subtype.ext; funext x
  obtain ⟨g,hg,he⟩ := local_division T f x
  change (U T).val x * divided T _ x = _
  rw [determined T _ x _ hg he,value_U]
  exact he.value.symm

theorem cancel (f g : A T) (h : U T * f = U T * g) : f = g := by
  have e (k : A T) (x : T.U) : divided T (U T * k) x = k.val x := by
    have hk := (D T).models k x
    refine (determined T _ x _ hk.1 ⟨(transverse_analytic _).mul hk.1,?_⟩).trans hk.value.symm
    filter_upwards [hk.2] with y hy
    exact congrArg₂ (· * ·) (value_U T y) hy
  exact Subtype.ext (funext fun x => (e f x).symm.trans ((congrArg (fun w => divided T w x) h).trans (e g x)))

def difference : R →ₗ[ℂ] A T where
  toFun := divide T
  map_add' x y := by
    apply cancel T
    rw [mul_add,identity,identity,identity,map_add,map_add]
    abel
  map_smul' x y := by
    apply cancel T
    simp only [mul_smul_comm,identity,map_smul,smul_sub,RingHom.id_apply]

end SharpPeriods.AlgebraicBundleThom
