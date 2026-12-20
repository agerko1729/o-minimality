module

public import PeriodAlgebraicBundleCurve.Family
public import PeriodCurveComparison.Denominator

@[expose] public section

/-! # Evaluation, differentiation and uniqueness on the punctured complex line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open CurveComparison Filter
open scoped Topology
namespace Rat
variable (p : Polynomial ℂ)
def poles := p.roots.toFinset
theorem regular (hp : p ≠ 0) (z : ℂ) : z ∈ line (poles p) ↔ p.eval z ≠ 0 := by
  simp [line,poles,Polynomial.mem_roots hp,Polynomial.IsRoot]
theorem exists_point (hp : p ≠ 0) : ∃ z, p.eval z ≠ 0 := by
  by_contra! h
  exact hp (Polynomial.funext (fun z => by simp [h z]))

def point (z : ℂ) (h : p.eval z ≠ 0) : Rat p →ₐ[ℂ] ℂ :=
  map z (isUnit_iff_ne_zero.mpr h)
theorem point_poly (z h f) : point p z h (embed p f) = f.eval z := poly _ _ _
def eval (v : Rat p) (z : ℂ) : ℂ := if h : p.eval z ≠ 0 then point p z h v else 0
theorem eq (v : Rat p) {z} (h : p.eval z ≠ 0) : eval p v z = point p z h v := dite_eq_left h

theorem presents {v : Rat p} {n : ℕ} {f : Polynomial ℂ} (h : embed p f = embed p (p^n)*v)
    {z} (hz : p.eval z ≠ 0) : eval p v z = f.eval z / (p^n).eval z := by
  have he := congrArg (point p z hz) h
  rw [map_mul,point_poly,point_poly,← eq _ _ hz] at he
  apply (eq_div_iff (by simp [hz])).mpr
  rw [mul_comm,he]

theorem separates (hp : p ≠ 0) (v : Rat p) (h : ∀ z, p.eval z ≠ 0 → eval p v z = 0) : v = 0 := by
  obtain ⟨n,f,hf⟩ := fraction p v
  have hc : p*f = 0 := by
    apply Polynomial.funext
    intro z
    by_cases hz : p.eval z = 0
    · simp [hz]
    have e := congrArg (point p z hz) hf
    rw [map_mul,point_poly,← eq _ v hz,h _ hz,mul_zero] at e
    simp [e]
  rw [(mul_eq_zero.mp hc).resolve_left hp,map_zero,map_pow] at hf
  exact ((unit p).pow n).mul_left_cancel (hf.symm.trans (mul_zero _).symm)

theorem same (hp : p ≠ 0) (v w : Rat p) (h : ∀ z, p.eval z ≠ 0 → eval p v z = eval p w z) : v = w :=
  sub_eq_zero.mp (separates p hp (v-w) fun z hz => by rw [eq _ _ hz,map_sub,← eq _ _ hz,← eq _ _ hz,h _ hz,sub_self])

theorem hasDerivAt (v : Rat p) {z} (hz : p.eval z ≠ 0) :
    HasDerivAt (eval p v) (eval p ((D p).op v) z) z := by
  obtain ⟨n,f,hf⟩ := fraction p v
  let u := p^n
  have hu : u.eval z ≠ 0 := by simp [u,hz]
  have hh : eval p v =ᶠ[𝓝 z] (fun x => f.eval x / u.eval x) :=
    (p.continuous.continuousAt.eventually_ne hz).mono fun x hx => presents p hf hx
  have t := congrArg (fun x => point p z hz ((D p).op x)) hf
  change embed p f = embed p u * v at hf
  change point p z hz ((D p).op (embed p f)) = point p z hz ((D p).op (embed p u*v)) at t
  simp only [(D p).product,differentiates,map_add,map_mul,point_poly] at t
  have h := congrArg (point p z hz) hf
  simp only [map_mul,point_poly] at h
  have he : eval p ((D p).op v) z = (f.derivative.eval z*u.eval z - f.eval z*u.derivative.eval z)/u.eval z^2 := by
    rw [eq _ _ hz,t,h]
    field_simp
    ring
  rw [he]
  exact ((f.hasDerivAt z).div (u.hasDerivAt z) hu).congr_of_eventuallyEq hh
end Rat

end SharpPeriods.AlgebraicBundleCurve


end

/-! ## Rational functions with designated poles and their generic values -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open CurveComparison
namespace Rat
variable (p : Polynomial ℂ) (hp : p ≠ 0)

include hp in
theorem invertible (q : Polynomial ℂ) (h : ∀ z, p.eval z ≠ 0 → q.eval z ≠ 0) : IsUnit (embed p q) := by
  obtain ⟨z,hz⟩ := exists_point p hp
  have ne : q ≠ 0 := fun e => h z hz (by simp [e])
  have he (w) (hw : w ∈ q.roots) : IsUnit (embed p (Polynomial.X-Polynomial.C w)) := by
    have qz := (Polynomial.mem_roots ne).mp hw
    have pz : p.IsRoot w := by by_contra a; exact h w a qz
    exact isUnit_of_dvd_unit (map_dvd (embed p) (Polynomial.dvd_iff_isRoot.mpr pz)) (unit p)
  have prod (v : Multiset ℂ) (hv : ∀ w ∈ v, w ∈ q.roots) :
      IsUnit (embed p (v.map (fun w => Polynomial.X-Polynomial.C w)).prod) := by
    induction v using Multiset.induction_on with
    | empty => simp
    | cons x v ih =>
      rw [Multiset.map_cons,Multiset.prod_cons,map_mul]
      exact (he x (hv x (by simp))).mul (ih fun w hw => hv w (by simp [hw]))
  rw [(IsAlgClosed.splits q).eq_prod_roots,map_mul]
  exact (((isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr ne)).map Polynomial.C).map _).mul
    (prod _ fun _ a => a)

include hp in
theorem realize {f : ℂ → ℂ} (h : Regular (poles p) f) : ∃ v : Rat p, EqOn (eval p v) f (line (poles p)) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨u,hu⟩ := invertible p hp b (fun z hz => (h z ((regular p hp z).mpr hz)).1)
  let v := embed p a * (↑u⁻¹:Rat p)
  have he : v * embed p b = embed p a := by rw [← hu,mul_assoc,Units.inv_mul,mul_one]
  refine ⟨v,fun z hz => ?_⟩
  rw [eq _ _ ((regular p hp z).mp hz),(h z hz).2,eq_div_iff (h z hz).1]
  simpa only [map_mul,point_poly] using congrArg (point p z ((regular p hp z).mp hz)) he

include hp in
theorem genericUnit : IsUnit (Polynomial.aeval (Nil.pos (0 : Fin 1)) p) :=
  let ⟨_,hz⟩ := exists_point p hp
  isUnit_iff_ne_zero.mpr (lift_ne hz)

def generic : Rat p →ₐ[ℂ] L := map (Nil.pos 0) (genericUnit p hp)
theorem generic_poly (u) : generic p hp (embed p u) = CurveComparison.lift u := poly _ _ _

theorem represents (v : Rat p) : Represents (poles p) (eval p v) (generic p hp v) := by
  obtain ⟨n,f,hf⟩ := fraction p v
  refine ⟨f,p^n,fun z hz => ?_,?_⟩
  · have he := (regular p hp z).mp hz
    exact ⟨by simp [he],presents p hf he⟩
  have ne := (genericUnit p hp).ne_zero
  change CurveComparison.lift p ≠ 0 at ne
  apply (eq_div_iff (by rw [map_pow]; exact pow_ne_zero _ ne)).mpr
  have he := congrArg (generic p hp) hf
  rw [map_mul,generic_poly,generic_poly] at he
  rw [mul_comm,he]
end Rat

end SharpPeriods.AlgebraicBundleCurve


end

/-! ## Global nilpotence of the cohomology matrix on the punctured line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open CurveComparison Horizontal.Principal AlgebraicBundleLine
open scoped Matrix
namespace Rat
variable (p : Polynomial ℂ) (hp : p ≠ 0)

theorem diff_lift (f : Polynomial ℂ) : ordinary.diff 0 (lift f) = lift f.derivative := by
  induction f using Polynomial.induction_on with
  | C a => simp [lift]
  | add a b h k => simp [h,k]
  | monomial n a h =>
    rw [pow_succ,← mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_X,mul_one]
    generalize Polynomial.C a * Polynomial.X ^ n = u at *
    have t : lift Polynomial.X = Nil.pos 0 := by simp [lift]
    rw [map_mul,ordinary.product,h,t,Nil.diff_pos,ite_eq_left rfl,mul_one,map_add,map_mul,t]

theorem commute (a : Rat p) : ordinary.diff 0 (generic p hp a) = generic p hp ((D p).op a) := by
  let E : SharpPeriods.Lattice.RingDerivative L := ⟨ordinary.diff 0,ordinary.product 0⟩
  have hd : ∀ f, E.op (Polynomial.aeval (Nil.pos (0:Fin 1)) f) =
      1 * Polynomial.aeval (Nil.pos (0:Fin 1)) f.derivative := fun f => by rw [one_mul]; exact diff_lift f
  exact (chain _ (genericUnit p hp) E 1 hd a).trans (one_mul _)
end Rat

namespace Family
variable {I R : Type} [CommRing R] [Algebra ℂ R] {X : Sheet ℂ R (Option I)} (B : Family X)

abbrev gen := Rat.generic B.p B.nz
abbrev poles := Rat.poles B.p
def A (z : ℂ) : Mat B.rank := fun i j => Rat.eval B.p (B.matrix i j) z
def genericMatrix := B.matrix.map B.gen
def genericConn := CurveComparison.connection B.genericMatrix
def extend : B.vector →ₗ[ℂ] (B.indices → L) := LinearMap.pi fun i => B.gen.toLinearMap.comp (LinearMap.proj i)

theorem extend_mul (u : B.base) (v : B.vector) : B.extend (u • v) = B.gen u • B.extend v :=
  funext fun i => map_mul B.gen _ (v i)

theorem extend_d (v : B.vector) : B.extend (B.nabla v) = B.genericConn.op 0 (B.extend v) := by
  funext i
  change B.gen ((Rat.D B.p).op (v i) + ∑ j,v j*B.matrix j i) =
    ordinary.diff 0 (B.gen (v i)) + ∑ j,B.gen (v j)*B.gen (B.matrix j i)
  simp only [gen,Rat.commute,map_add,map_sum,map_mul]

def map : WeylKatz.Map B.genericConn X.complex.op coefficients Nil.pos where
  hom := (B.extend.comp B.equiv.symm.toLinearMap).toAddMonoidHom
  scalar a v := by
    change B.extend (B.equiv.symm (a • v)) = _
    rw [map_smul,map_smul,← IsScalarTower.algebraMap_smul L]; rfl
  coord i v := by
    rw [Subsingleton.elim i 0]
    obtain ⟨w,rfl⟩ := B.bijective.2 v
    have e (u) : B.equiv.symm (B.value u) = u := B.equiv.symm_apply_apply u
    change B.extend (B.equiv.symm (X.complex.op.x 0 (B.value w))) = Nil.pos 0 • B.extend (B.equiv.symm (B.value w))
    rw [B.position,e,e,extend_mul,gen,Rat.generic_poly]
    simp [lift]
  deriv i v := by
    rw [Subsingleton.elim i 0]
    obtain ⟨w,rfl⟩ := B.bijective.2 v
    have e (u) : B.equiv.symm (B.value u) = u := B.equiv.symm_apply_apply u
    change B.extend (B.equiv.symm (X.complex.op.d 0 (B.value w))) = B.genericConn.op 0 (B.extend (B.equiv.symm (B.value w)))
    rw [B.connection,e,e,extend_d]

theorem generates : B.map.Generates := by
  let e := Pi.basisFun L B.indices
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  let a : B.vector := Pi.single i 1
  refine ⟨B.equiv a,?_⟩
  change B.extend (B.equiv.symm (B.equiv a)) = _
  rw [LinearEquiv.symm_apply_apply,Pi.basisFun_apply]
  funext j
  change B.gen (a j) = _
  by_cases h : j=i <;> simp [a,h]

theorem nilpotent [Fintype I] : Nilpotent B.poles B.A := by
  refine ⟨B.genericMatrix,fun i j => Rat.represents B.p B.nz _,B.rank,LinearEquiv.refl L _,?_⟩
  let e : Descent.Basis L L 1 := (LinearEquiv.funUnique (Fin 1) L L).symm
  exact B.map.arithmetic _ e (fun _ _ => rfl) X.projection.criterion
    (WeylKatz.eval_injective (n := 1) (L := L)) B.generates
end Family

end SharpPeriods.AlgebraicBundleCurve


end

/-! ## Solving the analytic equation with algebraic coefficients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCurve

open CurveComparison AlgebraicBundleLine
open scoped Matrix
namespace Family
variable {I R : Type} [CommRing R] [Algebra ℂ R] {X : Sheet ℂ R (Option I)} (B : Family X)

def eval (v : B.vector) (z : ℂ) : Vector B.rank := fun i => Rat.eval B.p (v i) z
theorem rational (v : B.vector) : Rational B.poles (B.eval v) :=
  fun i => (Rat.represents B.p B.nz (v i)).regular

def good := line B.poles
theorem iff (z) : z ∈ B.good ↔ B.p.eval z ≠ 0 := Rat.regular B.p B.nz z
theorem realize (y) (hy : Rational B.poles y) : ∃ v, EqOn (B.eval v) y B.good := by
  choose w hw using fun i => Rat.realize B.p B.nz (hy i)
  exact ⟨w,fun _ h => funext fun i => hw i h⟩

theorem eval_zero : B.eval 0 = 0 := by
  funext z i
  simp [eval,Rat.eval]

theorem same {v w} (h : EqOn (B.eval v) (B.eval w) B.good) : v = w :=
  funext fun i => Rat.same B.p B.nz _ _ fun z hz => congrFun (h ((B.iff z).mpr hz)) i

theorem solves (v : B.vector) : Solves B.A B.good (B.eval (B.nabla v)) (B.eval v) := by
  intro z hz
  have ne := (B.iff z).mp hz
  refine hasDerivAt_pi.mpr fun i => ?_
  have hh : (B.eval (B.nabla v) z - B.eval v z ᵥ* B.A z) i = Rat.eval B.p ((Rat.D B.p).op (v i)) z := by
    change Rat.eval B.p ((Rat.D B.p).op (v i) + ∑ j, v j * B.matrix j i) z -
      (∑ j, Rat.eval B.p (v j) z * Rat.eval B.p (B.matrix j i) z) = _
    simp only [Rat.eq _ _ ne,map_add,map_sum,map_mul,add_sub_cancel_right]
  rw [hh]
  exact Rat.hasDerivAt _ _ ne

theorem integrate {x y} (h : Solves B.A B.good (B.eval x) (B.eval y)) : B.nabla y = x := by
  refine B.same fun z hz => ?_
  exact sub_left_inj.mp ((B.solves y z hz).unique (h z hz))

theorem congr_solves {x x' y y'} (U : Set ℂ) (ho : IsOpen U) (hx : EqOn x x' U) (hy : EqOn y y' U)
    (h : Solves B.A U x y) : Solves B.A U x' y' := by
  intro z hz
  rw [← hx hz,← hy hz]
  exact (h z hz).congr_of_eventuallyEq (Filter.mem_of_superset (ho.mem_nhds hz) (fun _ hu => (hy hu).symm))

end Family

end SharpPeriods.AlgebraicBundleCurve
