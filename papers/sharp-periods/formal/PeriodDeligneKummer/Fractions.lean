module

public import PeriodDeligneKummer.Basic

@[expose] public section

/-! # Partial fraction spanning over an arbitrary base ring -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

namespace Poles
variable (P : Poles B n)

def poly : Polynomial B →ₗ[B] P.Ring := (IsScalarTower.toAlgHom B (Polynomial B) P.Ring).toLinearMap
abbrev part (i : Fin n) (k : ℕ) := P.u i ^ (k+1)
def all := P.poly.range ⊔ Submodule.span B (range (Function.uncurry P.part))

theorem polynomial (q : Polynomial B) : P.lift q ∈ P.all := Submodule.mem_sup_left ⟨q,rfl⟩
theorem power (i : Fin n) (k : ℕ) : P.u i ^ k ∈ P.all := by
  cases k with
  | zero => rw [pow_zero,← map_one P.lift]; exact P.polynomial _
  | succ k => exact Submodule.mem_sup_right (Submodule.subset_span ⟨(i,k),rfl⟩)

theorem divide_poly (i : Fin n) (q : Polynomial B) : P.u i * P.lift q ∈ P.all := by
  have hu : P.u i∈P.all := by simpa using P.power i 1
  have e : P.factor i ∣ q-C (q.eval (P.a i)) := dvd_iff_isRoot.mpr (by simp [IsRoot])
  obtain ⟨v,hv⟩ := e
  have he := congrArg P.lift (sub_eq_iff_eq_add.mp hv)
  rw [map_add,map_mul,P.value,P.constant] at he
  rw [he,mul_add,P.cancel,mul_comm (P.u i),← Algebra.smul_def]
  exact P.all.add_mem (P.polynomial _) (P.all.smul_mem _ hu)

theorem cross (i j : Fin n) (k : ℕ) :
    (P.a i-P.a j) • (P.u i * P.part j k) = P.u i * P.u j ^ k - P.part j k := by
  have e : P.c (P.a i-P.a j)=P.g j - P.g i := by unfold g;rw [map_sub];abel
  rw [Algebra.smul_def,e,sub_mul]
  rw [mul_left_comm (P.g j),← mul_assoc (P.g i),P.mul,one_mul]
  unfold part
  rw [pow_succ',← mul_assoc (P.g j),P.mul,one_mul]

theorem divide_power (i j : Fin n) (k : ℕ) : P.u i * P.u j^k∈P.all := by
  by_cases e : i=j
  · subst j;rw [← pow_succ'];exact P.power i (k+1)
  induction k with
  | zero => simpa using P.power i 1
  | succ k ih =>
    have hu := P.distinct i j e
    have he : (P.a i-P.a j) • (P.u i * P.part j k)∈P.all := by
      rw [P.cross]; exact P.all.sub_mem ih (P.power j (k+1))
    have hm := P.all.smul_mem ((hu.unit⁻¹ : Bˣ).val) he
    rw [smul_smul,show (hu.unit⁻¹:Bˣ).val*(P.a i-P.a j)=1 from hu.unit.inv_mul,one_smul] at hm
    exact hm

theorem divide (i : Fin n) {x : P.Ring} (hx : x∈P.all) : P.u i*x∈P.all := by
  have h : P.all ≤ P.all.comap (LinearMap.mulLeft B (P.u i)) := by
    refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨v,rfl⟩; exact P.divide_poly i v
    rintro _ ⟨⟨j,k⟩,rfl⟩;exact P.divide_power i j (k+1)
  exact h hx

theorem product_mem (s : Finset (Fin n)) {x : P.Ring} (hx : x∈P.all) :
    (∏i∈s,P.u i)*x∈P.all := by
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert i s hi ih => rw [Finset.prod_insert hi,mul_assoc];exact P.divide i ih

theorem spans : P.all=⊤ := by
  let a := ∏i,P.u i
  have hm : a*P.lift P.den=1 := by
    change (∏i,P.u i)*P.lift (∏i,P.factor i)=1
    simp only [map_prod,P.value,← Finset.prod_mul_distrib,P.mul',Finset.prod_const_one]
  have ha (k : ℕ) (x : P.Ring) (hx : x∈P.all) : a^k*x∈P.all := by
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ',mul_assoc];exact P.product_mem _ ih
  apply top_unique
  intro x _
  obtain ⟨k,v,hv⟩ := IsLocalization.Away.surj P.den x
  have h := ha k _ (P.polynomial v)
  rw [← hv,mul_left_comm,← mul_pow,hm,one_pow,mul_one] at h
  exact h

end Poles

end SharpPeriods.DeligneKummer


end

/-! ## Uniqueness of the principal parts at the disjoint poles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneKummer
open Polynomial
variable {B A : Type} [CommRing B] [CommRing A] {n m : ℕ}

namespace Poles
variable (P : Poles B n)

def rest (i : Fin n) := ∏j∈Finset.univ.erase i,P.factor j
theorem pair (i : Fin n) : P.factor i * P.rest i = P.den :=
  Finset.mul_prod_erase _ _ (Finset.mem_univ i)

theorem own (i) : IsUnit ((P.rest i).eval (P.a i)) := by
  rw [rest,eval_prod]
  apply IsUnit.prod_iff.mpr
  intro j hj
  simpa [factor] using P.distinct i j (Finset.mem_erase.mp hj).1.symm
theorem foreign {i j : Fin n} (e : i≠j) : (P.rest j).eval (P.a i)=0 := by
  rw [rest,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩) (by simp [factor])
theorem vanishes (i : Fin n) : P.den.eval (P.a i)=0 := by rw [← P.pair i,eval_mul];simp [factor]
theorem rest_eqn (i : Fin n) : P.lift (P.rest i)=P.lift P.den * P.u i := by
  rw [← congrArg P.lift (P.pair i),map_mul,P.value,mul_right_comm,P.mul,one_mul]

abbrev Indices (n : ℕ) := Fin n × ℕ
def clear (k : ℕ) (a : Indices n) := P.den^(k-a.2) * P.rest a.1 ^ (a.2+1)

theorem clear_lift (k) (a : Indices n) (h : a.2≤k) :
    P.lift (P.clear k a) = P.lift P.den^(k+1) * P.part a.1 a.2 := by
  rw [clear,map_mul,map_pow,map_pow,P.rest_eqn,mul_pow,← mul_assoc,← pow_add,show k-a.2+(a.2+1)=k+1 by omega]

theorem clear_unit (a : Indices n) : IsUnit ((P.clear a.2 a).eval (P.a a.1)) := by
  rw [clear,Nat.sub_self,pow_zero,one_mul,eval_pow]; exact (P.own a.1).pow _

theorem clear_zero {a z : Indices n} (h : z.2≤a.2) (e : z≠a) :
    (P.clear a.2 z).eval (P.a a.1)=0 := by
  rw [clear,eval_mul,eval_pow,eval_pow]
  rcases h.eq_or_lt with h | h
  · have hn : a.1≠z.1 := fun he => e (Prod.ext he.symm h)
    rw [P.foreign hn,zero_pow (by omega),mul_zero]
  rw [P.vanishes,zero_pow (by omega),zero_mul]

abbrev Coeff (B : Type) [CommRing B] (n : ℕ) := Indices n →₀ B
def polar : Coeff B n →ₗ[B] P.Ring := Finsupp.linearCombination B (Function.uncurry P.part)
theorem combination (x : Coeff B n) : P.polar x = ∑a∈x.support,x a • P.part a.1 a.2 := rfl

theorem highest (q : Polynomial B) (x : Coeff B n) (e : P.polar x=P.lift q)
    (a : Indices n) (ha : a∈x.support) (h : ∀z∈x.support,z.2≤a.2) : x a=0 := by
  have key : ∑z∈x.support,C (x z) * P.clear a.2 z = P.den^(a.2+1) * q := by
    apply P.injective
    rw [map_sum,map_mul,map_pow,← e,P.combination,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [map_mul,P.constant,P.clear_lift _ _ (h z hz),Algebra.smul_def,mul_left_comm]
  have eq := congrArg (Polynomial.eval (P.a a.1)) key
  rw [eval_finsetSum,eval_mul,eval_pow,P.vanishes,zero_pow (by omega),zero_mul,
    Finset.sum_eq_single_of_mem a ha (fun z hz he => by rw [eval_mul,P.clear_zero (h z hz) he,mul_zero]),
    eval_mul,eval_C] at eq
  exact (P.clear_unit a).mul_right_cancel (eq.trans (zero_mul _).symm)

theorem principal (q : Polynomial B) (x : Coeff B n) (e : P.polar x=P.lift q) : x=0 := by
  by_contra hn
  obtain ⟨a,ha,hh⟩ := Finset.exists_max_image x.support Prod.snd (Finsupp.support_nonempty_iff.mpr hn)
  exact Finsupp.mem_support_iff.mp ha (P.highest q x e a ha hh)

def normal : Polynomial B × Coeff B n →ₗ[B] P.Ring := P.poly.coprod P.polar
theorem independent : Injective P.normal := by
  refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  rintro ⟨q,x⟩ e
  change P.lift q + P.polar x=0 at e
  have hh := P.principal (-q) x (by rw [map_neg];exact eq_neg_of_add_eq_zero_right e)
  subst x
  rw [map_zero,add_zero,← map_zero P.lift] at e
  rw [P.injective e];rfl

theorem normal_onto : Surjective P.normal := by
  apply LinearMap.range_eq_top.mp
  rw [normal,LinearMap.range_coprod,polar,Finsupp.range_linearCombination]
  exact P.spans

def basis := LinearEquiv.ofBijective P.normal ⟨P.independent,P.normal_onto⟩
end Poles

end SharpPeriods.DeligneKummer
