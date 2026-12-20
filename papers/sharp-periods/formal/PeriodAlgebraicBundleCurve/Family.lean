module

public import PeriodAlgebraicBundleCurve.Arrow

@[expose] public section

/-! # Algebraic differentiation on a punctured line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open AlgebraicBundleLine
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
abbrev Rat (p : Polynomial K) := Localization.Away p
namespace Rat
variable (p : Polynomial K)
def embed := IsScalarTower.toAlgHom K (Polynomial K) (Rat p)
theorem loc : Proper.Localized (embed p).toRingHom p := AlgebraicBundleResidue.Coordinates.away _ _ _
theorem unit : IsUnit (embed p p) := (loc p).unit
theorem nz (h : p ≠ 0) : Injective (embed p) := by
  intro a b e
  obtain ⟨m,hm⟩ := (loc p).kill (a-b) (by change embed p (a-b) = 0; rw [map_sub,e,sub_self])
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ h))

theorem fraction (v : Rat p) : ∃ n f, embed p f = embed p (p^n)*v := by
  obtain ⟨n,f,h⟩ := (loc p).lift v
  exact ⟨n,f,by rw [map_pow]; exact h⟩

theorem common {J : Type} [Finite J] (v : J → Rat p) : ∃ n, ∃ f : J → Polynomial K,
    ∀ i, embed p (f i) = embed p (p^n)*v i := by
  let _ := Fintype.ofFinite J
  choose n f h using fun i => fraction p (v i)
  let m := Finset.univ.sup n
  have hm i : n i ≤ m := Finset.le_sup (Finset.mem_univ i)
  refine ⟨m,fun i => p^(m-n i)*f i,fun i => ?_⟩
  rw [map_mul,h,← mul_assoc,← map_mul,← pow_add,Nat.sub_add_cancel (hm i)]

def derivative : SharpPeriods.Lattice.RingDerivative (Polynomial K) :=
  ⟨Polynomial.derivative.toAddMonoidHom,fun _ _ => Polynomial.derivative_mul⟩
def D := ((loc p).extends_derivative derivative).choose
theorem differentiates (u) : (D p).op (embed p u) = embed p u.derivative :=
  ((loc p).extends_derivative derivative).choose_spec u

variable {p} (t : R) (h : IsUnit (Polynomial.aeval t p))
def map : Rat p →ₐ[K] R := IsLocalization.Away.liftAlgHom p h
theorem poly (u) : map t h (embed p u) = Polynomial.aeval t u := IsLocalization.Away.lift_eq _ h u

theorem chain (E : SharpPeriods.Lattice.RingDerivative R) (e : R)
    (he : ∀ f : Polynomial K, E.op (Polynomial.aeval t f) = e * Polynomial.aeval t f.derivative)
    (v : Rat p) : E.op (map t h v) = e * map t h ((D p).op v) := by
  obtain ⟨n,f,hf⟩ := fraction p v
  have ha := congrArg (fun a => E.op (map t h a)) hf
  have hb := congrArg (fun a => map t h ((D p).op a)) hf
  simp only [map_mul,poly,E.product,he] at ha
  simp only [(D p).product,differentiates,map_add,map_mul,poly] at hb
  have hu : IsUnit (Polynomial.aeval t (p^n)) := by rw [map_pow]; exact h.pow n
  apply hu.mul_left_cancel
  linear_combination e*hb-ha

end Rat

end SharpPeriods.AlgebraicBundleCurve


end

/-! ## A family with a free algebraic frame over the punctured line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open AlgebraicBundleLine AlgebraicBundleForms
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R] (X : Sheet K R (Option I))

structure Family extends Line.Frame X.complex.op where
  unit : IsUnit (Forms.poly X.frame p)

def localized [CharZero K] [Fintype I] (B : X.Frame) (p : Polynomial K) (hp : p ≠ 0) (hd : B.p ∣ p) :
    Family (X.away (Forms.poly X.frame p)) where
  toFrame := (Arrow.away X _).frame B p hp hd (AlgebraicBundleResidue.Coordinates.away R _ _)
  unit := by
    change IsUnit (Forms.poly (X.away (Forms.poly X.frame p)).frame p)
    rw [(Arrow.away X _).poly]
    exact IsLocalization.Away.algebraMap_isUnit _

namespace Family
variable {X} (B : Family X)
abbrev indices := Fin B.rank
abbrev base := Rat B.p
abbrev vector := B.indices → B.base
def coeff : B.base →ₐ[K] R := Rat.map X.t B.unit
theorem poly (f) : B.coeff (Rat.embed B.p f) = Forms.poly X.frame f := Rat.poly _ _ _
theorem diff (u : B.base) (i) : (X.frame.frame i).op (B.coeff u) =
    (if i = none then 1 else 0) * B.coeff ((Rat.D B.p).op u) :=
  Rat.chain X.t B.unit (X.frame.frame i) _ (fun f => Forms.diff X.frame f i) u

theorem vertical (u : B.base) (i : I) : (X.frame.frame (some i)).op (B.coeff u) = 0 := by simp [diff]
theorem horizontal (u : B.base) : (X.frame.frame none).op (B.coeff u) = B.coeff ((Rat.D B.p).op u) := by simp [diff]

def wt (u : B.base) : Map X.complex X.complex := Forms.mul X.frame (B.coeff u) (B.vertical u)
theorem wt_poly (f) (x) : (B.wt (Rat.embed B.p f)).h x = Line.ev X.complex.op f x := by
  rw [← Forms.weigh_eq]
  unfold wt Forms.weigh
  simp only [B.poly]

def rep (i : B.indices) : X.complex.Z := (X.complex.onto (B.v i)).choose
theorem representative (i) : X.complex.cls (B.rep i) = B.v i := (X.complex.onto (B.v i)).choose_spec

def forms (v : B.indices → Alt.Space I R) : B.vector →ₗ[K] Alt.Space I R where
  toFun a := ∑ i, B.coeff (a i) • v i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum,smul_assoc]

def generators (i : B.indices) : Alt.Space I R := (B.rep i).val
def section' : B.vector →ₗ[K] X.complex.Z := (B.forms B.generators).codRestrict _ (by
  intro v
  change ∑ i, ((B.wt (v i)).z (B.rep i)).val ∈ X.complex.Z
  apply Submodule.sum_mem
  intro i _
  exact ((B.wt (v i)).z (B.rep i)).property)
def value : B.vector →ₗ[K] X.complex.H := X.complex.cls.comp B.section'

theorem section_eq (a : B.vector) : B.section' a = ∑ i, (B.wt (a i)).z (B.rep i) := by
  apply Subtype.ext
  simp only [Submodule.coe_sum]; rfl

theorem at_poly (a : B.indices → Polynomial K) :
    B.value (fun i => Rat.embed B.p (a i)) = Line.sum X.complex.op B.v a := by
  simp only [value,LinearMap.comp_apply,section_eq,map_sum,← Map.cls,representative,wt_poly,Line.sum]

theorem forms_mul (v) (b : B.base) (a : B.vector) :
    B.forms v (b • a) = B.coeff b • B.forms v a := by
  change (∑ i, B.coeff (b*a i) • v i) = B.coeff b • (∑ i,B.coeff (a i) • v i)
  rw [Finset.smul_sum]
  simp only [map_mul,mul_smul]

theorem value_mul (b : B.base) (a : B.vector) : B.value (b • a) = (B.wt b).h (B.value a) :=
  congrArg X.complex.cls (Subtype.ext (B.forms_mul B.generators b a))

theorem wt_injective (b : B.base) (hb : IsUnit b) : Injective (B.wt b).h := by
  apply ((B.wt b).bijective ?_).1
  change Bijective (fun v : Alt.Space I R => B.coeff b • v)
  obtain ⟨u,hu⟩ := hb.map B.coeff
  rw [← hu]
  exact ⟨fun _ _ h => u.isUnit.smul_left_cancel.mp h,
    fun y => ⟨(↑u⁻¹ : R) • y,by dsimp only; rw [← mul_smul,Units.mul_inv,one_smul]⟩⟩

theorem bijective : Bijective B.value := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro a ha
    obtain ⟨n,f,hf⟩ := Rat.common B.p a
    have e : (fun i => Rat.embed B.p (f i)) = Rat.embed B.p (B.p^n) • a := funext hf
    have h : Line.sum X.complex.op B.v f = 0 := by rw [← B.at_poly,e,B.value_mul,LinearMap.mem_ker.mp ha,map_zero]
    have hi := B.independent f h
    have hu : IsUnit (Rat.embed B.p (B.p^n)) := by rw [map_pow]; exact (Rat.unit _).pow n
    apply hu.smul_eq_zero.mp
    rw [← e]
    exact funext fun i => by rw [hi,map_zero]; rfl
  intro x
  obtain ⟨n,f,hf⟩ := B.full x
  have hu : IsUnit (Rat.embed B.p (B.p^n)) := by rw [map_pow]; exact (Rat.unit _).pow n
  obtain ⟨u,he⟩ := hu
  let a : B.vector := fun i => Rat.embed B.p (f i)
  refine ⟨(↑u⁻¹:B.base) • a,B.wt_injective _ u.isUnit ?_⟩
  rw [← B.value_mul,← mul_smul,Units.mul_inv,one_smul,he,B.wt_poly,hf,B.at_poly]

def equiv := LinearEquiv.ofBijective B.value B.bijective
end Family

end SharpPeriods.AlgebraicBundleCurve


end

/-! ## An algebraic Gauss–Manin matrix and explicit coboundaries -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open AlgebraicBundleLine AlgebraicBundleForms
open scoped Matrix
variable {K R I : Type} [Field K] [CommRing R] [Algebra K R]
namespace Family
variable {X : Sheet K R (Option I)} (B : Family X)
def matrix : Matrix B.indices B.indices B.base := fun i => B.equiv.symm (X.complex.op.d 0 (B.v i))
theorem image (i) : B.value (B.matrix i) = X.complex.op.d 0 (B.v i) := B.equiv.apply_symm_apply _

theorem derivative (i) : ∃ v : Alt.Space I R,
    Forms.flow X.frame (B.generators i) = B.forms B.generators (B.matrix i) + Forms.d X.frame v := by
  have h := (B.image i).symm
  rw [← B.representative,X.complex.flow_cls] at h
  obtain ⟨v,hv⟩ := (X.complex.equality _ _).mp h
  exact ⟨v,(sub_eq_iff_eq_add'.mp hv.symm)⟩

def error (i : B.indices) : Alt.Space I R := (B.derivative i).choose
theorem flow (i) : Forms.flow X.frame (B.generators i) = B.forms B.generators (B.matrix i) + Forms.d X.frame (B.error i) :=
  (B.derivative i).choose_spec

def nabla (a : B.vector) : B.vector := (fun i => (Rat.D B.p).op (a i)) + a ᵥ* B.matrix

theorem expand (a : B.vector) (v) : B.forms v (a ᵥ* B.matrix) = B.forms (fun i => B.forms v (B.matrix i)) a := by
  change (∑ j, B.coeff (∑ i,a i*B.matrix i j) • v j) = ∑ i, B.coeff (a i) • (∑ j,B.coeff (B.matrix i j) • v j)
  simp only [map_sum,map_mul,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

theorem correction (a : B.vector) :
    Forms.flow X.frame (B.forms B.generators a) = B.forms B.generators (B.nabla a) + Forms.d X.frame (B.forms B.error a) := by
  rw [nabla,map_add,expand]
  change Forms.flow X.frame (∑ i,B.coeff (a i) • B.generators i) =
    (∑ i,B.coeff ((Rat.D B.p).op (a i)) • B.generators i) +
    (∑ i,B.coeff (a i) • B.forms B.generators (B.matrix i)) + Forms.d X.frame (∑ i,B.coeff (a i) • B.error i)
  rw [map_sum,map_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Forms.derivative,B.horizontal,Forms.constant _ _ (B.vertical _),B.flow,smul_add,add_assoc]

theorem connection (a : B.vector) : X.complex.op.d 0 (B.value a) = B.value (B.nabla a) := by
  simp only [value,LinearMap.comp_apply,X.complex.flow_cls]
  apply (X.complex.equality _ _).mpr
  exact ⟨B.forms B.error a,(sub_eq_iff_eq_add'.mpr (B.correction a)).symm⟩

theorem position (a : B.vector) :
    X.complex.op.x 0 (B.value a) = B.value (Rat.embed B.p Polynomial.X • a) := by
  rw [B.value_mul,B.wt_poly,Line.ev,Polynomial.aeval_X]
end Family

end SharpPeriods.AlgebraicBundleCurve
