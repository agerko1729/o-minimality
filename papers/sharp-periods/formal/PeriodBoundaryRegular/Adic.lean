module

public import PeriodBoundaryLattice.Theorem
public import PeriodBoundaryRegular.Hull

@[expose] public section

/-!
# Adic approximation of the coordinate functions
-/

namespace SharpPeriods.BoundaryRegular

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Continuity of the Euler derivative in the adic topology
-/

section d4small

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable {A : Sq K r} {P : Submodule O (Row K r)}
def Small (n : ℕ) (x : K) := ∃ v : O, x=t^n * inc v

theorem clear (x : K) : ∃k:ℕ,∃u:O,t^k*x=inc u := by
  obtain ⟨k,hk⟩ := full 1 (fun _=>x)
  obtain ⟨u,hu⟩ := member'.mp (member.mpr hk)
  exact ⟨k,u 0,(congrFun hu 0).symm⟩

namespace Small
variable {x y : K} {n k : ℕ}
theorem zero (n) : Small n 0 := ⟨0,by rw [map_zero,mul_zero]⟩
theorem lower (h : Small k x) (hk : n≤k) : Small n x := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨X^(k-n)*u,by rw [map_mul,map_pow,←mul_assoc,←pow_add,Nat.add_sub_of_le hk]⟩
theorem add (h : Small n x) (g : Small n y) : Small n (x+y) := by
  obtain ⟨u,rfl⟩ := h;obtain ⟨v,rfl⟩ := g
  exact ⟨u+v,by rw [map_add,mul_add]⟩
theorem neg (h : Small n x) : Small n (-x) := by
  obtain ⟨u,rfl⟩ := h;exact ⟨-u,by rw [map_neg,mul_neg]⟩
theorem mul (h : Small n x) (g : Small k y) : Small (n+k) (x*y) := by
  obtain ⟨u,rfl⟩ := h;obtain ⟨v,rfl⟩ := g
  exact ⟨u*v,by rw [pow_add,map_mul,mul_mul_mul_comm]⟩
theorem bounded (h : Small (n+k) x) (v : O) (hv : t^k*y=inc v) : Small n (x*y) := by
  obtain ⟨u,rfl⟩ := h
  refine ⟨u*v,?_⟩
  rw [pow_add,map_mul,←hv]
  ring

theorem diff (h : Small n x) : Small n (euler.op x) := by
  obtain ⟨u,rfl⟩ := h
  have he (k : ℕ) : euler.op (t^k)=(k:K)*t^k := by
    induction k with
    | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul,map_one] using euler_const 1
    | succ k ih => rw [pow_succ,euler.product,ih,euler_X,Nat.cast_add,Nat.cast_one];ring
  have hu : euler.op (inc u)=inc (X*(derivative 0).op u) := by rw [map_mul,←differential_inc];rfl
  refine ⟨n*u+X*(derivative 0).op u,?_⟩
  rw [euler.product,he,hu,map_add,map_mul inc (n:O),map_natCast]
  ring
end Small

def Converges (a : ℕ→K) (x : K) := ∀n:ℕ,∀ᶠ j in atTop, Small n (a j-x)

namespace Converges
variable {a b : ℕ→K} {x y : K}
theorem of_order (h : ∀j,Small j (a j-x)) : Converges a x :=
  fun n=>(eventually_ge_atTop n).mono fun j hj=>(h j).lower hj
theorem const (x : K) : Converges (fun _=>x) x := by
  intro n;exact .of_forall fun _=>by rw [sub_self];exact Small.zero n
theorem add (h : Converges a x) (g : Converges b y) : Converges (fun j=>a j+b j) (x+y) := by
  intro n
  filter_upwards [h n,g n] with j hj gj
  rw [add_sub_add_comm]
  exact hj.add gj
theorem neg (h : Converges a x) : Converges (fun j=>-(a j)) (-x) := by
  intro n;filter_upwards [h n] with j hj
  simpa only [neg_sub_neg,neg_sub] using hj.neg
theorem mul (h : Converges a x) (g : Converges b y) : Converges (fun j=>a j*b j) (x*y) := by
  obtain ⟨k,u,hu⟩ := clear x
  obtain ⟨l,v,hv⟩ := clear y
  intro n
  filter_upwards [h n,g 0,h (n+l),g (n+k)] with j ha hb ha' hb'
  have he : a j*b j-x*y=(a j-x)*(b j-y)+(a j-x)*y+(b j-y)*x := by ring
  rw [he]
  exact ((ha.mul hb).add (ha'.bounded v hv)).add (hb'.bounded u hu)
theorem diff (h : Converges a x) : Converges (fun j=>euler.op (a j)) (euler.op x) := by
  intro n;filter_upwards [h n] with j hj
  rw [←map_sub];exact hj.diff
theorem sum {ι : Type} (J : Finset ι) {a : ι→ℕ→K} {x : ι→K} (h : ∀i,Converges (a i) (x i)) :
    Converges (fun j=>∑i∈J,a i j) (∑i∈J,x i) := by
  induction J using Finset.induction_on with
  | empty => exact const 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem contact {A : Rect K r s} {B : ℕ→Rect K r s}
    (h : ∀i j,Converges (fun k=>B k i j) (A i j)) (n : ℕ) : ∀ᶠk in atTop,Contact n A (B k) := by
  filter_upwards [eventually_all.mpr fun i=>eventually_all.mpr fun j=>h i j n] with k hk
  choose V hV using hk
  exact ⟨V,Matrix.ext hV⟩

theorem test {B : ℕ→Sq K r} (h : ∀i j,Converges (fun k=>B k i j) (A i j)) :
    ∀ᶠk in atTop,Nearby.Regular (connection A) ↔ Nearby.Regular (connection (B k)) := by
  obtain ⟨m,hm⟩ := bounded A
  exact (contact h (m*r+1)).mono fun _ hk=>(finite_jet hm hk).1

end Converges

end d4small

/-!
## The normalized lattice and its residue are locally constant in the adic topology
-/

section d4tight

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable {A : Sq K r} {P : Submodule O (Row K r)}
variable {B : ℕ→Sq K r}

theorem Converges.tight (h : ∀i j,Converges (fun k=>B k i j) (A i j)) (hp : P.FG)
    (hu : Nearby.Full X P) :
    ∀ᶠ k in atTop,∀x∈P,(connection (B k)).op x-(connection A).op x ∈ lower P X := by
  obtain ⟨i,hi⟩ := Nearby.uniform hp fun x _=>full r x
  obtain ⟨j,hj⟩ := Nearby.uniform (finite r) fun x _=>hu x
  filter_upwards [Converges.contact h (j+i+1)] with k hk x hx
  obtain ⟨H,hH⟩ := hk
  obtain ⟨y,hy⟩ := member'.mp (member.mpr (hi (lower_mem _ _ hx)))
  change ((fun a=>euler.op (x a)) + x ᵥ* B k) - ((fun a=>euler.op (x a)) + x ᵥ* A)∈_
  rw [add_sub_add_left_eq_sub,←vecMul_sub,hH,vecMul_smul,pow_succ',pow_add,mul_smul,mul_smul,
    ←smul_vecMul,←hy,←embed_vec]
  change algebraMap O K X • ((algebraMap O K X)^j • _)∈_
  rw [←map_pow,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]
  exact lower_mem _ _ (hj (lower_mem _ _ ⟨_,rfl⟩))

theorem Converges.normal {S : Set ℚ} (h : ∀i j,Converges (fun k=>B k i j) (A i j)) (p : Normal (connection A) S P) :
    ∀ᶠ k in atTop,Normal (connection (B k)) S P ∧
      ∀x∈P,(connection (B k)).op x-(connection A).op x∈lower P X := by
  obtain ⟨q,hq,ht⟩ := p.tame
  filter_upwards [Converges.tight h p.finite p.full] with k hk
  exact ⟨⟨p.finite,p.full,q,hq,transfer ht hk⟩,hk⟩

theorem Converges.pull {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ}
    (u : Fin n→R) (Y : Fin n→Sq R r) {f : R →ₐ[ℂ] K} {g : ℕ→(R →ₐ[ℂ] K)}
    (h : ∀a,Converges (fun k=>g k a) (f a)) (i j : Fin r) :
    Converges (fun k=>BoundaryLattice.pull u Y (g k) i j) (BoundaryLattice.pull u Y f i j) :=
  Converges.sum Finset.univ fun t=>(h (u t)).diff.mul (h (Y t i j))

end d4tight

/-!
## Adic approximation of the coordinate functions
-/

section d4top

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable {A : Sq K r} {P : Submodule O (Row K r)}

theorem Small.of_analytic {u v : K} {f g b : ℂ→ℂ} {n : ℕ} (hu : Rep u f) (hv : Rep v g)
    (hb : AnalyticAt ℂ b 0) (he : ∀ᶠz in 𝓝[≠] 0,f z=g z+z^n*b z) : Small n (u-v) := by
  have h := hu.unique ((hv.add ((Rep.parameter.pow n).mul (Rep.analytic hb))).congr (he.mono fun _ h=>h.symm))
  exact ⟨_,sub_eq_iff_eq_add'.mpr h⟩

theorem Converges.polynomials {R : Type} [CommRing R] [Algebra ℂ R]
    {n : ℕ} (π : MvPolynomial (Fin n) ℂ →ₐ[ℂ] R) (hπ : Surjective π)
    {f : R →ₐ[ℂ] K} {g : ℕ→(R →ₐ[ℂ] K)}
    (h : ∀i,Converges (fun k=>g k (π (MvPolynomial.X i))) (f (π (MvPolynomial.X i)))) :
    ∀a,Converges (fun k=>g k a) (f a) := by
  intro a
  obtain ⟨p,rfl⟩ := hπ a
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [←MvPolynomial.algebraMap_eq,AlgHom.commutes]
    exact Converges.const _
  | add p q hp hq => simp only [map_add];exact hp.add hq
  | mul_X p i hp => simp only [map_mul];exact hp.mul (h i)

theorem Converges.unit {a : ℕ→K} {x : K} (h : Converges a x) (hx : x≠0) :
    ∀ᶠj in atTop,∃u:O,origin u=1 ∧ a j=inc u*x := by
  have hm := (h.mul (Converges.const x⁻¹)) 1
  rw [mul_inv_cancel₀ hx] at hm
  filter_upwards [hm] with j hj
  obtain ⟨u,hu⟩ := hj
  refine ⟨X*u+1,by rw [map_add,map_mul,map_one,show origin X=0 from rfl,zero_mul,zero_add],?_⟩
  rw [pow_one] at hu
  rw [map_add,map_mul,map_one]
  change a j=(t*inc u+1)*x
  rw [←hu,sub_add_cancel,inv_mul_cancel_right₀ hx]

theorem Converges.ne {a : ℕ→K} {x : K} (h : Converges a x) (hx : x≠0) : ∀ᶠj in atTop,a j≠0 := by
  filter_upwards [h.unit hx] with j hj
  obtain ⟨u,hu,he⟩ := hj
  rw [he]
  exact mul_ne_zero (((unit_iff u).mpr (hu.trans_ne one_ne_zero)).map inc).ne_zero hx

theorem Converges.inv {a : ℕ→K} {x : K} (h : Converges a x) (hx : x≠0) : Converges (fun k=>(a k)⁻¹) x⁻¹ := by
  have hg := (h.add (Converges.const (-x))).mul (Converges.const (-(x^2)⁻¹))
  intro n
  filter_upwards [h.unit hx,hg n] with j hj hj'
  obtain ⟨u,hu,he⟩ := hj
  obtain ⟨v,rfl⟩ := (unit_iff u).mpr (hu.trans_ne one_ne_zero)
  let U := Units.map inc.toMonoidHom v
  have hn : (U:K)≠0 := Units.ne_zero _
  have hh : (a j)⁻¹-x⁻¹=(a j + -x)*(-(x^2)⁻¹)*inc (↑v⁻¹:O) := by
    change a j=(U:K)*x at he
    rw [he,show inc (↑v⁻¹:O)=(U:K)⁻¹ from Units.val_inv_eq_inv_val U]
    field_simp
    ring
  rw [hh]
  simp only [add_neg_cancel,zero_mul,sub_zero] at hj'
  exact hj'.mul (k:=0) ⟨_,by rw [pow_zero,one_mul]⟩

end d4top

end
end SharpPeriods.BoundaryRegular
