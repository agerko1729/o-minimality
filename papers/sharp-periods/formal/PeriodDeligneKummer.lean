module

public import PeriodDeligneKummer.Derivative

@[expose] public section

/-! # Computing primitives by their residues -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

namespace Poles
variable (P : Poles B n)
variable [Algebra ℂ B]

theorem integer (k : ℕ) : IsUnit ((k:B)+1) := by
  have h : ((k+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simpa using ((isUnit_iff_ne_zero.mpr h).map (algebraMap ℂ B))

theorem derivative_kernel (q : Polynomial B) (h : q.derivative=0) : q=C (q.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_C_of_ne_zero (by omega)]
    have he := congrArg (Polynomial.coeff · k) h
    rw [coeff_derivative,coeff_zero] at he
    exact (integer (B:=B) k).mul_right_cancel (he.trans (zero_mul _).symm)

theorem antiderivative (q : Polynomial B) : ∃t:Polynomial B,t.derivative=q := by
  induction q using Polynomial.induction_on' with
  | add _ _ hu hv =>
    obtain ⟨u,eu⟩ := hu
    obtain ⟨v,ev⟩ := hv
    exact ⟨u+v,by rw [map_add,eu,ev]⟩
  | monomial k c =>
    let u := (integer (B:=B) k).unit
    refine ⟨monomial (k+1) (c * (u⁻¹:Bˣ).val),?_⟩
    rw [derivative_monomial,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_assoc,
      show (u⁻¹:Bˣ).val*((k:B)+1)=1 from u.inv_mul,mul_one]

theorem kernel (x : P.Ring) (h : P.dx x=0) : ∃a,P.c a=x := by
  have hx : (P.basis.symm x).2=0 := by
    ext ⟨i,k⟩
    change P.coeff i k x=0
    have e := P.next i k x
    rw [h,map_zero,eq_comm,neg_eq_zero] at e
    exact (integer (B:=B) k).mul_left_cancel (e.trans (mul_zero _).symm)
  let q := (P.basis.symm x).1
  have he : P.lift q=x := by
    apply P.basis.symm.injective
    rw [P.basis_poly];exact Prod.ext rfl hx.symm
  rw [← he,P.dx_poly,← map_zero P.lift] at h
  have e := derivative_kernel _ (P.injective h)
  exact ⟨q.coeff 0,(P.constant _).symm.trans ((congrArg P.lift e.symm).trans he)⟩

omit [Algebra ℂ B] in
theorem unit_log (i) : P.logs (Pi.single i 1) = P.u i := by
  change ∑j,(Pi.single i 1 : Fin n → B) j • P.u j=_
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj;simp [hj]
  simp

theorem exact_plus_logs : P.dx.toLinearMap.range ⊔ P.logs.range = ⊤ := by
  apply P.generate
  · intro q
    obtain ⟨t,ht⟩ := antiderivative q
    exact Submodule.mem_sup_left ⟨P.lift t,(P.dx_poly t).trans (congrArg P.lift ht)⟩
  intro i k
  cases k with
  | zero => exact Submodule.mem_sup_right ⟨Pi.single i 1,by rw [P.unit_log,part,pow_one]⟩
  | succ k =>
    have hu := (integer (B:=B) k).unit.inv_mul
    have e := P.dx_part i k
    let a : B := ((integer (B:=B) k).unit⁻¹ : Bˣ).val
    apply Submodule.mem_sup_left
    use -(a • P.part i k)
    change P.dx (-(a • P.part i k)) = _
    rw [map_neg,show P.dx (a • P.part i k)=a • P.dx (P.part i k) from P.dx.toLinearMap.map_smul _ _,
      e,smul_neg,neg_neg,smul_smul,show a*((k:B)+1)=1 from hu,one_smul]

theorem primitive (x : P.Ring) : ∃y,P.dx y+P.logs (P.res x)=x := by
  have hx : x∈P.dx.toLinearMap.range ⊔ P.logs.range := by rw [P.exact_plus_logs];exact Submodule.mem_top
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,he⟩ := Submodule.mem_sup.mp hx
  change P.dx u+P.logs v=x at he
  refine ⟨u,?_⟩
  rw [← he,map_add,P.vanishes_on,P.identity,zero_add]

theorem exact_iff (x : P.Ring) : (∃y,P.dx y=x) ↔ P.res x=0 := by
  constructor
  · rintro ⟨y,rfl⟩;exact P.vanishes_on y
  intro h
  obtain ⟨y,hy⟩ := P.primitive x
  rw [h,map_zero,add_zero] at hy;exact ⟨y,hy⟩
end Poles

end SharpPeriods.DeligneKummer


end

/-! ## The logarithmic basis for the relative de Rham cone -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

namespace Marks
variable {P : Poles B n} (M : Marks P m)

abbrev Omega := P.Ring × Ring B m
def d : P.Ring →ₗ[B] Omega (P:=P) (m:=m) := P.dx.toLinearMap.prod M.eval.toLinearMap
abbrev H := Omega (P:=P) (m:=m) ⧸ M.d.range
abbrev cls := M.d.range.mkQ
abbrev Index (m n : ℕ) := Fin m ⊕ Fin n
abbrev V := Index m n → B

/-- Representatives use the negative marked function, so the endpoint
differences pair positively with paths from the reference mark. -/
def normal : V (B:=B) (m:=m) (n:=n) →ₗ[B] Omega (P:=P) (m:=m) where
  toFun x := (P.logs (fun i => x (.inr i)),Fin.cons 0 (fun j => -x (.inl j)))
  map_add' x y := by
    apply Prod.ext
    · exact map_add P.logs _ _
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp [add_comm]
  map_smul' a x := by
    apply Prod.ext
    · exact map_smul P.logs _ _
    funext i
    refine Fin.cases (by simp) (fun j => ?_) i
    simp

abbrev entry := M.cls.comp (normal (P:=P) (m:=m))

variable [Algebra ℂ B]

theorem coordinates (x : Omega (P:=P) (m:=m)) :
    ∃v t,normal (P:=P) v+M.d t=x := by
  obtain ⟨y,hy⟩ := P.primitive x.1
  let t := y+P.c (x.2 0-M.eval y 0)
  have hd : P.dx t=P.dx y := by rw [show t=_+_ from rfl,map_add,Derivation.map_algebraMap,add_zero]
  have e : M.eval t 0=x.2 0 := by
    rw [show t=_+_ from rfl,map_add,AlgHom.commutes]
    change M.eval y 0 + (x.2 0-M.eval y 0)=x.2 0
    abel
  let v : Index m n → B := Sum.elim (fun j => M.eval t j.succ-x.2 j.succ) (P.res x.1)
  refine ⟨v,t,Prod.ext ?_ (funext fun j => ?_)⟩
  · change P.logs (P.res x.1)+P.dx t=x.1
    rw [hd,add_comm,hy]
  refine Fin.cases ?_ (fun i => ?_) j
  · change 0+M.eval t 0=x.2 0;rw [zero_add,e]
  change -(M.eval t i.succ-x.2 i.succ)+M.eval t i.succ=x.2 i.succ
  abel

theorem zero {v : Index m n → B} {t : P.Ring} (e : normal (P:=P) v=M.d t) : v=0 ∧ t=0 := by
  have hd : P.logs (fun i => v (.inr i))=P.dx t := congrArg Prod.fst e
  have hr := congrArg P.res hd
  rw [P.identity,P.vanishes_on] at hr
  rw [hr,map_zero] at hd
  obtain ⟨a,ha⟩ := P.kernel t hd.symm
  have hm : Fin.cons 0 (fun j => -v (.inl j))=M.eval t := congrArg Prod.snd e
  have hx := congrFun hm 0
  rw [← ha,AlgHom.commutes] at hx
  have h : t=0 := by rw [← ha,show a=0 from hx.symm,map_zero]
  rw [h,map_zero] at hm
  refine ⟨funext fun i => ?_,h⟩
  rcases i with i|i
  · exact neg_eq_zero.mp (congrFun hm i.succ)
  exact congrFun hr i

theorem bijective : Bijective M.entry := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro v hv
    obtain ⟨t,ht⟩ := (Submodule.Quotient.mk_eq_zero _).mp hv
    exact (M.zero ht.symm).1
  intro v
  obtain ⟨x,rfl⟩ := M.d.range.mkQ_surjective v
  obtain ⟨y,t,he⟩ := M.coordinates x
  have h : x-normal (P:=P) y ∈ M.d.range := ⟨t,by rw [← he,add_sub_cancel_left]⟩
  exact ⟨y,((Submodule.Quotient.eq _).mpr h).symm⟩

def frame : (Index m n → B) ≃ₗ[B] M.H := LinearEquiv.ofBijective M.entry M.bijective

end Marks

end SharpPeriods.DeligneKummer


end

/-! ## The logarithmic computation for marked punctured lines -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

structure Claims : Prop where
  marked : ∀ {B : Type} [CommRing B] {n m} {P : Poles B n} (M : Marks P m),Surjective M.eval
  smooth : ∀ {B : Type} [CommRing B] {n} (P : Poles B n),Algebra.Smooth B P.Ring
  fractions : ∀ {B : Type} [CommRing B] {n} (P : Poles B n),Bijective P.normal
  derivative : ∀ {B : Type} [CommRing B] {n} (P : Poles B n)
    {M : Type} [AddCommGroup M] [Module B M] [Module P.Ring M] (D : Derivation B P.Ring M)
    [IsScalarTower B P.Ring M] (x : P.Ring), D x=P.dx x • D P.t
  residue : ∀ {B : Type} [CommRing B] {n} (P : Poles B n) [Algebra ℂ B] (x : P.Ring),
    (∃y,P.dx y=x) ↔ P.res x=0
  basis : ∀ {B : Type} [CommRing B] {n m} {P : Poles B n} (M : Marks P m) [Algebra ℂ B],
    Bijective M.entry

theorem verified : Claims where
  marked := Marks.onto
  smooth := Poles.smooth
  fractions := fun P => ⟨P.independent,P.normal_onto⟩
  derivative := Poles.derivation
  residue := Poles.exact_iff
  basis := Marks.bijective

end SharpPeriods.DeligneKummer
