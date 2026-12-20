module

public import PeriodAlgebraicBundleStokes
public import PeriodCurveComparison.Surjection
public import PeriodCurveComparison.Exact
public import PeriodRelativeBettiStrata.Punctured

@[expose] public section

/-! # An open slice of an affine family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
variable (X : Sheet ℂ R (Option I)) (E : Emb R) (U : Set ℂ)
abbrev base := fun z : Pt R => z X.t
abbrev above := base X ⁻¹' U
omit [Fintype I] in
theorem open' (ho : IsOpen U) : IsOpen (above X U) := ho.preimage (AffineRings.continuous_eval _)
omit [Fintype I] in
theorem central_iff (a : ℂ) (z : Pt R) : z ∈ central X a ↔ base X z = a := sub_eq_zero
variable {a : ℂ} (ha : a ∈ U)
omit [Fintype I] in
include ha in
theorem sub : central X a ⊆ above X U := fun x hx => show base X x ∈ U from ((central_iff _ _ x).mp hx).symm ▸ ha

abbrev co := cochains E (above X U)
abbrev atFiber := cochains (embedFiber X a) univ
abbrev res := slice E X a (sub X U ha)
abbrev fiberMap (a : ℂ) := integrate (embedFiber X a) (X.fiber a) univ

variable {X} (B : Family X)
def Fibration := ∀ V : Set ℂ, IsOpen V → V ⊆ B.good → ∀ [ContractibleSpace V],
  ∀ z ∈ V, RelativeBetti.Strata.Inserts (base X) V z

omit [Fintype I] in
theorem isGood (x : Pt R) : x X.t ∈ B.good := by
  apply (B.iff _).mpr
  have h := (B.unit.map x).ne_zero
  change x (Polynomial.aeval X.t B.p) ≠ 0 at h
  rw [← Polynomial.aeval_algHom_apply] at h
  exact h

theorem exists_fibration (Y : Sheet ℂ R (Option I)) :
    ∃ (p : Polynomial ℂ) (A : Family (Y.away (Forms.poly Y.frame p))), A.p = p ∧ Fibration A := by
  have := Y.finiteType
  obtain ⟨s,h⟩ := RelativeBetti.Strata.generic_line Y.t ∅
  obtain ⟨p,C,e,hp⟩ := exists_family Y s
  refine ⟨p,C,e,fun V _ hV _ z hz => ?_⟩
  have ha : Disjoint V (s : Set ℂ) := disjoint_left.mpr fun _ hx hy => hV hx (hp hy)
  exact h.localized ha hz p (Localization.Away (Polynomial.aeval Y.t p)) (fun z hz => e ▸ (C.iff z).mp (hV hz))

variable (ho : IsOpen U) (hU : U ⊆ B.good) [ContractibleSpace U]
omit [Fintype I] in
include ho hU in
theorem res_bijective (h : Fibration B) : Bijective (res X E U ha).h := by
  obtain ⟨e,he⟩ := h U ho hU a ha
  have H : central X a = {x | base X x = a} := Set.ext (central_iff X a)
  let t := ((Homeomorph.setCongr H).toHomotopyEquiv).trans e
  let c := (described_central E X a).captures
  let v := (full E).open' (open' X U ho)
  have eq : Cochains.inclusion (sub X U ha) = t.toFun := ContinuousMap.ext (fun x => Subtype.ext (he (Homeomorph.setCongr H x)).symm)
  have hk : Bijective (cut E (sub X U ha)).h := by
    rw [cut,← Cochains.induced_cut c v,eq]
    exact Cochains.induced_bijective c v t
  have key := (center_bijective X E a).comp hk
  rw [show ⇑(center X E a).h ∘ ⇑(cut E (sub X U ha)).h = ⇑(res X E U ha).h from
    funext fun x => ((center X E a).trans _ x).symm] at key
  exact key

end SharpPeriods.AlgebraicBundleSlice


end

/-! ## Analytic scalars pulled back by the first coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
variable (X : Sheet ℂ R (Option I)) {E : Emb R} {U : Set ℂ} (ho : IsOpen U)
abbrev D := region X (open' X U ho)
abbrev P := Analytic.directions X (open' X U ho)
abbrev embed := algebraic X (open' X U ho)
abbrev lift := Clear.lift (embed X ho) I

def scalar (y : ℂ → ℂ) (h : DifferentiableOn ℂ y U) : (D X ho).Scalar :=
  ⟨fun x => y (base X x.val),fun x => ⟨fun v => y (v none),
    (show AnalyticAt ℂ y ((D X ho).q x none) from h.analyticAt (ho.mem_nhds x.property)).comp (f := fun v : Vec (Option I) => v none) (contDiff_apply ℂ _ _).contDiffAt.analyticAt,EventuallyEq.rfl⟩⟩

theorem scalar_d (y h) (i) (x : above X U) :
    (((D X ho).field i).op (scalar X ho y h)).val x = if i=none then deriv y (base X x.val) else 0 := by
  let t := (D X ho).q x
  have k : AnalyticAt ℂ y (t none) := h.analyticAt (ho.mem_nhds x.property)
  have m : (D X ho).Models (scalar X ho y h).val x (fun v => y (v none)) :=
    ⟨k.comp (f := fun v : Vec (Option I) => v none) (contDiff_apply ℂ _ _).contDiffAt.analyticAt,EventuallyEq.rfl⟩
  change ((D X ho).partial' i _).val x = _
  rw [(D X ho).partial_eq m]
  have he := (k.differentiableAt.hasDerivAt.comp_hasFDerivAt t (hasFDerivAt_apply (𝕜 := ℂ) none t)).fderiv
  change fderiv ℂ (y ∘ (fun v : Vec (Option I) => v none)) t _ = _
  rw [he]
  cases i <;> simp [t,base,Sheet.t,region,coords]

theorem scalar_v (y h) (i : I) : ((P X ho).frame (some i)).op (scalar X ho y h) = 0 :=
  Subtype.ext <| funext fun z => (scalar_d X ho y h _ z).trans (ite_eq_right (Option.some_ne_none _))

theorem lift_d (v : Form I R) : (P X ho).d (lift X ho v) = lift X ho (Forms.d X.frame v) :=
  Forms.chain _ _ _ (fun i => AlgebraicBundleSheet.derivative X _ (some i)) v
theorem lift_flow (v : Form I R) : (P X ho).flow (lift X ho v) = lift X ho (Forms.flow X.frame v) :=
  Subtype.ext <| funext fun _ => AlgebraicBundleSheet.derivative X _ none _

variable {X} (B : Family X)
omit [Fintype I] in
theorem evaluated (v : B.base) (z : Pt R) : z (B.coeff v) = Rat.eval B.p v (base X z) := by
  obtain ⟨n,p,hp⟩ := Rat.fraction B.p v
  have h (q : Polynomial ℂ) : z (B.coeff (Rat.embed B.p q)) = q.eval (base X z) := by
    rw [B.poly,Forms.poly,← Polynomial.aeval_algHom_apply]; rfl
  have e := congrArg (fun y => z (B.coeff y)) hp
  simp only [map_mul,h] at e
  have ne := (B.iff _).mp (isGood B z)
  rw [Rat.presents B.p hp ne,eq_div_iff (by simp [ne])]
  rw [mul_comm,e]

end SharpPeriods.AlgebraicBundleSlice


end

/-! ## Holomorphic solutions and their corrected representatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
variable {X : Sheet ℂ R (Option I)} (B : Family X) {U : Set ℂ} (ho : IsOpen U)
    {b : B.vector} {y : ℂ → CurveComparison.Vector B.rank} (h : CurveComparison.Solves B.A U (B.eval b) y)
def row (i : B.indices) : (D X ho).Scalar :=
  scalar X ho (fun z => y z i) (fun z hz => (hasDerivAt_pi.mp (h z hz) i).differentiableAt.differentiableWithinAt)

theorem row_constant (i : B.indices) (j : I) : ((P X ho).frame (some j)).op (row B ho h i) = 0 := scalar_v _ _ _ _ _

theorem row_flow (i : B.indices) :
    ((P X ho).frame none).op (row B ho h i) + ∑ j, row B ho h j * embed X ho (B.coeff (B.matrix j i)) =
      embed X ho (B.coeff (b i)) := by
  apply Subtype.ext
  funext z
  let v := base X z.val
  have eq := (hasDerivAt_pi.mp (h v z.property) i).deriv
  have he : (((P X ho).frame none).op (row B ho h i)).val z =
      B.eval b v i - ∑ j, y v j * B.A v j i := by
    exact (scalar_d X ho (fun x => y x i) _ none z).trans ((ite_eq_left rfl).trans eq)
  change (D X ho).atPoint z (_ + _) = z.val (B.coeff (b i))
  rw [map_add,map_sum]
  change (((P X ho).frame none).op (row B ho h i)).val z + ∑ j, y v j * z.val (B.coeff (B.matrix j i)) = _
  simp only [he,evaluated B]
  exact sub_add_cancel _ _

abbrev sMul {L J : Type} [CommRing L] : SMul L (Form J L) := inferInstance
local instance (Y : Sheet ℂ R (Option I)) {W : Set ℂ} (g : IsOpen W) : SMul (D Y g).Scalar (Form I (D Y g).Scalar) := sMul
abbrev arr (Y : Sheet ℂ R (Option I)) {W : Set ℂ} (g : IsOpen W) : Form I R →ₗ[ℂ] Form I (D Y g).Scalar := lift Y g
abbrev combine (w : B.indices → Form I R) : Form I (D X ho).Scalar := ∑ i, row B ho h i • arr X ho (w i)
def surface : Pair I (D X ho).Scalar := (combine B ho h B.generators,combine B ho h B.error)
def vertical (b : B.vector) : Pair I R := (0,B.forms B.generators b)
def horizontal (b : B.vector) : Pair I R := (B.forms B.generators b,B.forms B.error b)

omit [Fintype I] in
theorem vertical_closed (b : B.vector) : X.complex.cone.d (vertical B b) = 0 := X.complex.inr_closed _ (B.section' b).property
omit [Fintype I] in
theorem horizontal_d (b : B.vector) : X.complex.cone.d (horizontal B b) = vertical B (B.nabla b) :=
  Prod.ext (B.section' b).property (sub_eq_iff_eq_add.mpr (B.correction b))
omit [Fintype I] in
theorem vertical_zero : vertical B 0 = 0 := Prod.ext rfl (map_zero _)

theorem d_combine (w) :
    (P X ho).d (combine B ho h w) = combine B ho h (fun i => Forms.d X.frame (w i)) := by
  simp only [combine,map_sum,Directions.constant _ _ _ (row_constant B ho h _),lift_d]

theorem double_sum :
    combine B ho h (fun i => B.forms B.generators (B.matrix i)) =
      ∑ i, (∑ j, row B ho h j * embed X ho (B.coeff (B.matrix j i))) • arr X ho (B.generators i) := by
  change (∑ i,row B ho h i • arr X ho (∑ j, B.coeff (B.matrix i j) • B.generators j)) = _
  simp only [map_sum,Finset.sum_smul,Finset.smul_sum,mul_smul,arr,lift,Clear.smul]
  rw [Finset.sum_comm]

theorem flow_gen :
    (P X ho).flow (combine B ho h B.generators) =
      arr X ho (B.forms B.generators b) + (P X ho).d (combine B ho h B.error) := by
  rw [d_combine]
  simp only [combine,map_sum,Directions.product,lift_flow,B.flow,map_add,smul_add,Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 1
  change (∑ i, ((P X ho).frame none).op (row B ho h i) • arr X ho (B.generators i)) +
    combine B ho h (fun i => B.forms B.generators (B.matrix i)) = _
  rw [double_sum,← Finset.sum_add_distrib]
  change _ = arr X ho (∑ i,B.coeff (b i) • B.generators i)
  simp only [← add_smul,map_sum,arr,lift,Clear.smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun t : (D X ho).Scalar => t • arr X ho (B.generators i)) (row_flow B ho h i)

theorem surface_d : (P X ho).diff (surface B ho h) = (0, arr X ho (B.forms B.generators b)) := by
  have he (i) : Forms.d X.frame (B.generators i) = 0 := (B.rep i).property
  apply Prod.ext
  · change (P X ho).d (combine B ho h B.generators) = 0
    rw [d_combine]
    simp [combine,he]
  change (P X ho).flow (combine B ho h B.generators) - (P X ho).d (combine B ho h B.error) = _
  rw [flow_gen]
  exact add_sub_cancel_right (arr X ho (B.forms B.generators b)) ((P X ho).d (combine B ho h B.error))

end SharpPeriods.AlgebraicBundleSlice


end

/-! ## Primitives in tame cochains on an open subset of the family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
variable {X : Sheet ℂ R (Option I)} (B : Family X) (E : Emb R) {U : Set ℂ} (ho : IsOpen U)
    {b : B.vector} {y : ℂ → CurveComparison.Vector B.rank} (h : CurveComparison.Solves B.A U (B.eval b) y)

abbrev global := cochains E (univ : Set (Pt R))
abbrev total := joined E X univ
abbrev part (V : Set ℂ) := cut E (subset_univ (above X V))
abbrev center' (a : ℂ) := slice E X a (subset_univ _)
def signal (c : B.vector) := (total (X := X) E).f (vertical B c)
def primitive : (co X E U).E := (hol E X (open' X U ho)).pairing (surface B ho h)
theorem signal_zero : signal B E 0 = 0 := by rw [signal,vertical_zero]; exact map_zero _
theorem signal_closed (c : B.vector) : (global E).d (signal B E c) = 0 :=
  (total E).cycle _ (vertical_closed B c)

theorem derivative : (co X E U).d (primitive B E ho h) = (part E U).f (signal B E b) := by
  unfold primitive
  rw [Model.deriv,surface_d]
  symm
  apply Model.agree
  intro z
  refine Prod.ext ?_ rfl
  exact (map_zero (Clear.lift z.val I)).trans (map_zero (Clear.lift ((D X ho).atPoint z) I)).symm

theorem equals {c} (eq : EqOn (B.eval c) y U) :
    (part (X := X) E U).f ((total (X := X) E).f (horizontal B c)) = primitive B E ho h := by
  apply Model.agree
  intro z
  have t (s : B.indices → Form I R) : Clear.lift z.val I (B.forms s c) =
      Clear.lift ((D X ho).atPoint z) I (combine B ho h s) := by
    change Clear.lift z.val I (∑ i, B.coeff (c i) • s i) = _
    simp only [combine,map_sum,Clear.smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evaluated B,show Rat.eval B.p (c i) (base X z.val) = y (base X z.val) i from congrFun (eq z.property) i]
    rfl
  exact Prod.ext (t _) (t _)

end SharpPeriods.AlgebraicBundleSlice


end

/-! ## Fiber values of an arbitrary primitive -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSlice

open AlgebraicBundleLine AlgebraicBundleCurve AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleForms Filter
open scoped Topology AffineRings Matrix
variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I]
variable {X : Sheet ℂ R (Option I)} (B : Family X) (E : Emb R) {U : Set ℂ} (ho : IsOpen U)
    {b : B.vector} {y : ℂ → CurveComparison.Vector B.rank} (h : CurveComparison.Solves B.A U (B.eval b) y)
    (a : ℂ)
abbrev cycle := (Forms.total (X.fiber a).frame).Z
def rowAt : (Fin B.rank → ℂ) →ₗ[ℂ] cycle (X := X) a where
  toFun v := ∑ i, v i • (X.restrict a).z (B.rep i)
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul,Finset.smul_sum]
def valueAt := (fiberMap X a).z.comp (rowAt B a)
def period := (atFiber X (a := a)).cls.comp (valueAt B a)

theorem fiber_value (ha : a ∈ U) :
    (res X E U ha).f (primitive B E ho h) = (valueAt B a (y a)).val := by
  apply Model.center
  intro z
  let t : above X U := ⟨pre (X.cut a) z,sub X U ha (inside X a (mem_univ z))⟩
  have he : base X t.val = a := (central_iff _ _ _).mp (inside X a (mem_univ z))
  change Clear.lift ((D X ho).atPoint t) I (combine B ho h B.generators) =
    Clear.lift z I (rowAt B a (y a)).val
  have eq : (rowAt B a (y a)).val = ∑ i, y a i • Clear.lift (X.cut a) I (B.generators i) := by
    unfold rowAt
    change (∑ i, y a i • (X.restrict a).z (B.rep i)).val = _
    simp only [Submodule.coe_sum,Submodule.coe_smul]; rfl
  rw [eq]
  simp only [combine,map_sum,Clear.smul,map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (D X ho).atPoint t (row B ho h i) = y a i from congrArg (fun z => y z i) he]
  rfl

theorem vertical_center (v : X.complex.cone.E) :
    (center' (X := X) E a).f ((total E).f v) = (fiberMap X a).f ((X.restrict a).f v.1) :=
  (ordinary E X univ).center a (subset_univ _) v _ (fun _ => rfl)
theorem center_signal (v : B.vector) : (center' (X := X) E a).f (signal B E v) = 0 := by
  refine (vertical_center E a (vertical B v)).trans ?_
  change (fiberMap X a).f ((X.restrict a).f 0) = 0
  rw [map_zero,map_zero]
omit [Fintype I] in
theorem center_part (ha : a ∈ U) (v) : (res X E U ha).f ((part E U).f v) = (center' (X := X) E a).f v := rfl

def FiberTheorem := ∀ z ∈ B.good, Compared (embedFiber X z) (X.fiber z)
theorem period_bijective (k : FiberTheorem B) (ha : a ∈ B.good) : Bijective (period B a) := by
  let F := X.basis a B.toFrame ((B.iff a).mp ha)
  have hF (i) : F i = (X.restrict a).h (B.v i) := X.basis_apply _ _ _ _
  have hm (v) : (Forms.total (X.fiber a).frame).cls (rowAt B a v) = F.equivFun.symm v := by
    change (Forms.total (X.fiber a).frame).cls (∑ i, v i • (X.restrict a).z (B.rep i)) = _
    rw [Module.Basis.equivFun_symm_apply]
    simp only [map_sum,map_smul,hF,← Map.cls,B.representative]
  have hh : ⇑(period B a) = ⇑(fiberMap X a).h ∘ ⇑F.equivFun.symm := by
    funext v
    simp only [comp_apply,← hm,Map.cls]; rfl
  rw [hh]
  exact (k _ ha).comp F.equivFun.symm.bijective

end SharpPeriods.AlgebraicBundleSlice
