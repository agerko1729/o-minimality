module

public import PeriodVariation.Coordinates
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Kaehler.Polynomial

@[expose] public section

/-! # An exact Kähler basis and its dual vector fields -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Coordinates

open KaehlerDifferential
open scoped TensorProduct

variable {K : Type} [CommRing K] [Algebra ℂ K] {ι : Type}
    (b : Module.Basis ι K (KaehlerDifferential ℂ K)) (t : ι → K)

def field (i : ι) : Derivation ℂ K K := (b.coord i).compDer (D ℂ K)

theorem of_basis (h : ∀ i, b i = D ℂ K (t i)) : Coordinates t (field b) := by
  refine ⟨fun i j => ?_,?_⟩
  · change b.repr (D ℂ K (t j)) i = _
    rw [← h,Module.Basis.repr_self,Finsupp.single_apply]
    simp only [eq_comm]
  rw [← funext h,b.span_eq]

variable {t} {d : ι → Derivation ℂ K K} (hc : Coordinates t d)

include hc in
theorem independent [Fintype ι] : LinearIndependent K (fun j => D ℂ K (t j)) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
  have he := congrArg (d i).liftKaehlerDifferential hg
  simp only [map_sum,map_smul,map_zero,Derivation.liftKaehlerDifferential_comp_D,hc.dual,smul_eq_mul] at he
  simpa using he

def basis [Fintype ι] : Module.Basis ι K (KaehlerDifferential ℂ K) :=
  Module.Basis.mk hc.independent hc.span.ge

theorem basis_apply [Fintype ι] (i : ι) : hc.basis i = D ℂ K (t i) :=
  Module.Basis.mk_apply _ _ _

def centered (t : ι → K) (p : K →ₐ[ℂ] ℂ) (j : ι) := t j - algebraMap ℂ K (p (t j))

theorem vanishes (p : K →ₐ[ℂ] ℂ) (i : ι) : p (centered t p i) = 0 := by simp [centered]

include hc in
theorem center (p : K →ₐ[ℂ] ℂ) : Coordinates (centered t p) d := by
  refine ⟨fun i j => ?_,?_⟩
  · simpa only [centered,map_sub,Derivation.map_algebraMap,sub_zero] using hc.dual i j
  simpa only [centered,map_sub,Derivation.map_algebraMap,sub_zero] using hc.span

variable (K ι) [Algebra (MvPolynomial ι ℂ) K] [IsScalarTower ℂ (MvPolynomial ι ℂ) K]
    [Algebra.FormallyEtale (MvPolynomial ι ℂ) K]

def axes (i : ι) := algebraMap (MvPolynomial ι ℂ) K (MvPolynomial.X i)

def frame : Module.Basis ι K (KaehlerDifferential ℂ K) :=
  ((mvPolynomialBasis ℂ ι).baseChange K).map (tensorKaehlerEquivOfFormallyEtale ℂ (MvPolynomial ι ℂ) K)

theorem etale : Coordinates (axes K ι) (field (frame K ι)) := by
  refine of_basis _ _ fun i => ?_
  simp only [frame,Module.Basis.map_apply,Module.Basis.baseChange_apply,mvPolynomialBasis_apply,axes]
  rw [← tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearEquiv.apply_symm_apply]

end SharpPeriods.Variation.Coordinates


end

/-! # A square presentation of a smooth parameter algebra -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase

variable (K : Type) [CommRing K] [Algebra ℂ K] (n : ℕ)

/-- Together with n parameters, the equations give a square system. -/
structure Equations where
  a : ℕ
  morphism : AffineRings.P (n+a) →ₐ[ℂ] K
  onto : Surjective morphism
  equation : Fin a → AffineRings.P (n+a)
  spans : Ideal.span (range equation) = RingHom.ker morphism.toRingHom

namespace Equations

variable {K n} (Q : Equations K n)

def affine : Affine K := ⟨_,Q.morphism,Q.onto⟩

theorem rel (i : Fin Q.a) : Q.morphism (Q.equation i) = 0 :=
  (Q.spans.le (Ideal.subset_span (mem_range_self i)))

end Equations

variable {m : ℕ}

abbrev val (f : AffineRings.P m) (x : Space m) := MvPolynomial.aeval x f

theorem poly_analytic (f : AffineRings.P m) (x : Space m) : AnalyticAt ℂ (val f) x := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    have e : val (MvPolynomial.C c : AffineRings.P m) = (fun _ => c) := funext fun x => MvPolynomial.aeval_C _ _
    rw [e]
    exact analyticAt_const
  | add a b ha hb =>
    rw [show val (a+b) = (fun x => val a x + val b x) from funext fun x => map_add _ _ _]
    exact ha.add hb
  | mul_X a i ha =>
    rw [show val (a*MvPolynomial.X i) = (fun x => val a x * x i) from funext fun x => by simp [val]]
    exact ha.mul (Horizontal.proj_analytic _ _)

variable (x v : Space m) (a b : AffineRings.P m)

def rate := fderiv ℂ (val a) x v

theorem rate_C (c : ℂ) : rate x v (MvPolynomial.C c) = 0 := by
  unfold rate
  rw [show val (MvPolynomial.C c : AffineRings.P m) = (fun _ => c) from funext fun u => MvPolynomial.aeval_C _ _,
    fderiv_const_apply]
  rfl

theorem rate_X (j : Fin m) : rate x v (MvPolynomial.X j) = v j := by
  unfold rate
  rw [show val (MvPolynomial.X j : AffineRings.P m) = (fun z => z j) from funext fun u => MvPolynomial.aeval_X _ _]
  exact congrArg (fun D : Space m →L[ℂ] ℂ => D v) (ContinuousLinearMap.proj j : Space m →L[ℂ] ℂ).hasFDerivAt.fderiv

theorem rate_add : rate x v (a+b) = rate x v a + rate x v b := by
  unfold rate
  rw [show val (a+b) = val a + val b from funext fun y => map_add _ _ _,
    fderiv_add (poly_analytic a x).differentiableAt (poly_analytic b x).differentiableAt]
  rfl

theorem rate_mul : rate x v (a*b) = val a x * rate x v b + val b x * rate x v a := by
  unfold rate
  rw [show val (a*b) = val a * val b from funext fun y => map_mul _ _ _,
    fderiv_mul (poly_analytic a x).differentiableAt (poly_analytic b x).differentiableAt]
  rfl

def tangent : Homotopy.Tangent ℂ (AffineRings.P m) ℂ where
  point := MvPolynomial.aeval x
  rate := { toFun := rate x v, map_add' := rate_add x v, map_zero' := by rw [← MvPolynomial.C_0,rate_C] }
  product := rate_mul x v
  base := rate_C x v

end SharpPeriods.Variation.SmoothBase


end

/-! # Descending ambient tangent vectors to the coordinate ring -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase

open SharpPeriods.Homotopy

variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
    (u : R →ₐ[ℂ] K) (h : Surjective u) (S : Tangent ℂ R ℂ)

def annihilator : Ideal R where
  carrier := {a | S.point a = 0 ∧ S.rate a = 0}
  zero_mem' := ⟨map_zero _,map_zero _⟩
  add_mem' hx hy := by simp only [mem_ofPred_eq,map_add,hx.1,hx.2,hy.1,hy.2,add_zero,and_self]
  smul_mem' a x hx := by
    change S.point (a*x) = 0 ∧ S.rate (a*x) = 0
    simp only [map_mul,S.product,hx.1,hx.2,mul_zero,zero_mul,add_zero,and_self]

variable (e : RingHom.ker u.toRingHom ≤ annihilator S)

include e in
theorem agree {a b : R} (he : u a = u b) : S.rate a = S.rate b := by
  have hf : a-b ∈ RingHom.ker u.toRingHom := (map_sub u a b).trans (sub_eq_zero.mpr he)
  exact sub_eq_zero.mp ((map_sub S.rate a b).symm.trans (e hf).2)

def derivative (c : K) := S.rate (h c).choose

include e in
theorem derivative_apply (a : R) : derivative u h S (u a) = S.rate a :=
  agree u S e (h _).choose_spec

include e in
theorem le_ker : RingHom.ker u.toRingHom ≤ RingHom.ker S.point.toRingHom :=
  fun _ hb => (e hb).1

def descends : Tangent ℂ K ℂ where
  point := AlgHom.liftOfSurjective u h S.point (le_ker u S e)
  rate := {
    toFun := derivative u h S
    map_add' a b := by
      obtain ⟨x,rfl⟩ := h a
      obtain ⟨y,rfl⟩ := h b
      rw [← map_add,derivative_apply u h S e,derivative_apply u h S e,derivative_apply u h S e,map_add]
    map_zero' := by rw [← map_zero u,derivative_apply u h S e,map_zero] }
  base z := by
    change derivative u h S (algebraMap ℂ K z) = 0
    rw [← u.commutes,derivative_apply u h S e,S.base]
  product a b := by
    obtain ⟨x,rfl⟩ := h a
    obtain ⟨y,rfl⟩ := h b
    rw [AlgHom.liftOfSurjective_apply,AlgHom.liftOfSurjective_apply]
    change derivative u h S (u x * u y) = S.point x * derivative u h S (u y) + S.point y * derivative u h S (u x)
    rw [← map_mul,derivative_apply u h S e,derivative_apply u h S e,derivative_apply u h S e,S.product]

variable {l : ℕ} {t : Fin l → K} {d : Fin l → Derivation ℂ K K} (hc : Coordinates t d)

include hc in
theorem coordinate_null (V : Tangent ℂ K ℂ) (hz : ∀ i, V.rate (t i) = 0) (a : K) : V.rate a = 0 := by
  let _ := V.point.toRingHom.toAlgebra
  let _ : IsScalarTower ℂ K ℂ := IsScalarTower.of_algebraMap_eq fun c => (V.point.commutes c).symm
  let D := Coordinates.slope V.point V.rate V.base (map_add V.rate) V.product
  have he : D = 0 := hc.separates hz
  exact congrArg (fun f : Derivation ℂ K ℂ => f a) he

end SharpPeriods.Variation.SmoothBase


end

/-! # Nonsingularity of parameters and relations -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.SmoothBase.Equations

variable {K : Type} [CommRing K] [Algebra ℂ K] {n : ℕ} (Q : Equations K n)
    (t : Fin n → K) {d : Fin n → Derivation ℂ K K} (hc : Coordinates t d)

def repr (b : K) : AffineRings.P (n+Q.a) := Q.affine.lift b

def system : Fin (n+Q.a) → AffineRings.P (n+Q.a) := Fin.append (fun i => Q.repr (t i)) Q.equation

def map (x : Space (n+Q.a)) : Space (n+Q.a) := fun i => val (Q.system t i) x

theorem analytic (x : Space (n+Q.a)) : AnalyticAt ℂ (Q.map t) x :=
  analyticAt_pi_iff.mpr fun _ => poly_analytic _ _

theorem entries (x v : Space (n+Q.a)) (i : Fin (n+Q.a)) :
    fderiv ℂ (Q.map t) x v i = rate x v (Q.system t i) := by
  have h := (ContinuousLinearMap.proj i : Space (n+Q.a) →L[ℂ] ℂ).hasFDerivAt.comp x
    (Q.analytic t x).differentiableAt.hasFDerivAt
  exact congrArg (fun D : Space (n+Q.a) →L[ℂ] ℂ => D v) h.fderiv.symm

include hc in
theorem separates (x : Space (n+Q.a)) (hx : ∀ j, val (Q.equation j) x = 0) :
    Injective (fderiv ℂ (Q.map t) x) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro v hv
  change fderiv ℂ (Q.map t) x v = 0 at hv
  let S := tangent x v
  have he i : S.rate (Q.system t i) = 0 := (Q.entries t x v i).symm.trans (congrFun hv i)
  have hm : RingHom.ker Q.morphism.toRingHom ≤ annihilator S := by
    rw [← Q.spans,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    refine ⟨hx i,?_⟩
    simpa only [system,Fin.append_right] using he (Fin.natAdd n i)
  let V := descends Q.morphism Q.onto S hm
  have hV (a) : V.rate (Q.morphism a) = S.rate a := derivative_apply _ _ _ hm _
  have hz (i) : V.rate (t i) = 0 := by
    have h : Q.morphism (Q.repr (t i)) = t i := Q.affine.lift_eq _
    rw [← h,hV]
    simpa only [system,Fin.append_left] using he (i.castAdd Q.a)
  change v = 0
  funext i
  exact (rate_X x v i).symm.trans ((hV _).symm.trans (coordinate_null hc V hz _))

end SharpPeriods.Variation.SmoothBase.Equations
