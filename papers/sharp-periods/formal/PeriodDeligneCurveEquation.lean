module

public import PeriodDeligneCurveField

@[expose] public section

/-! # Coefficient bounds in the polynomial line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveEquation
open DeligneCurveField
variable {L:Type} [Field L] [Algebra ℂ L] {z:L}
def powers (z:L) (n:ℕ) : Submodule ℂ L := Submodule.span ℂ {x|∃k≤n,x=z^k}
theorem basic {k n:ℕ} (h:k≤n) : z^k∈powers z n := Submodule.subset_span ⟨k,h,rfl⟩
theorem mono {n k:ℕ} (h:n≤k) : powers z n≤powers z k :=
  Submodule.span_mono (by rintro _ ⟨i,e,rfl⟩;exact ⟨i,e.trans h,rfl⟩)
theorem upper {n} : powers z n≤(ground z).toSubmodule :=
  Submodule.span_le.mpr (by
    rintro _ ⟨k,_,rfl⟩
    exact (ground z).pow_mem (Algebra.subset_adjoin (mem_singleton _)) _)
theorem contains (x:ground z) : ∃n:ℕ,(x:L)∈powers z n := by
  have h : (x:L)∈Algebra.adjoin ℂ {z} := x.prop
  rw [Algebra.adjoin_singleton_eq_range_aeval] at h
  obtain ⟨p,h⟩ := h
  refine ⟨p.natDegree,?_⟩
  change Polynomial.aeval z p=(x:L) at h
  rw [←h,Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
  exact Submodule.sum_mem _ (fun k hk => by
    rw [←Algebra.smul_def]
    exact Submodule.smul_mem _ _ (basic (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))

theorem divide (e:z≠0) {n} {x:L} (h:x∈powers z n) : x/z^n∈powers z⁻¹ n := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,w,rfl⟩ := hx
    rw [show z^k/z^n=z⁻¹^(n-k) by rw [inv_pow,pow_sub₀ z e w, mul_inv_rev,inv_inv,div_eq_mul_inv]]
    exact basic (Nat.sub_le ..)
  | zero => simp
  | add _ _ _ _ a b => rw [add_div];exact Submodule.add_mem _ a b
  | smul k x _ b => rw [smul_div_assoc];exact Submodule.smul_mem _ _ b
end SharpPeriods.DeligneCurveEquation


end

/-! ## Bounded monic equations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveEquation
open DeligneCurveField
variable {L:Type} [Field L] [Algebra ℂ L] {z:L}
def Bounded (z:L) (N:ℕ) (a:L) := ∃k:ℕ,0<k ∧ ∃c:Fin k→L,
  (∀i,c i∈powers z N) ∧ a^k=∑i,c i*a^i.val
variable {N:ℕ} {a:L}
theorem Bounded.larger (h:Bounded z N a) {M} (e:N≤M) : Bounded z M a := by
  obtain ⟨k,t,c,u,r⟩ := h
  exact ⟨k,t,c,fun i => mono e (u i),r⟩
theorem exists_bound (h:a∈ring z) : ∃N,Bounded z N a := by
  change IsIntegral (ground z) a at h
  let p := minpoly (ground z) a
  let k := p.natDegree
  have t : 0<k := minpoly.natDegree_pos h
  have e : Polynomial.aeval a p=0 := minpoly.aeval ..
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Finset.sum_range_succ,
    (minpoly.monic h).coeff_natDegree,map_one,one_mul] at e
  let c : Fin k → ground z := fun i => -p.coeff i
  choose n hn using fun i => contains (c i)
  refine ⟨_,k,t,fun i => c i,fun i => mono (Finset.le_sup (Finset.mem_univ i)) (hn i),?_⟩
  change a^k=∑i:Fin k,algebraMap (ground z) L (-p.coeff i.val)*a^i.val
  simp only [map_neg,neg_mul,Finset.sum_neg_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap (ground z) L (p.coeff i)*a^i) k]
  exact eq_neg_of_add_eq_zero_right e
end SharpPeriods.DeligneCurveEquation


end

/-! ## Clearing poles on the opposite chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveEquation
open DeligneCurveField
variable {L:Type} [Field L] [Algebra ℂ L] {z:L}
open Polynomial
variable {N:ℕ} {a:L}
theorem equation {k:ℕ} (c:Fin k→L) (h:∀i,c i∈ground z) (e:a^k=∑i,c i*a^i.val) : a∈ring z := by
  let b : Fin k→ground z := fun i => ⟨c i,h i⟩
  let p : Polynomial (ground z) := ∑i,monomial i.val (b i)
  have d : p.degree<k := by
    rw [degree_lt_iff_coeff_zero]
    intro j r
    simp only [p,finsetSum_coeff,coeff_monomial]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (ne_of_lt (i.isLt.trans_le r))
  change IsIntegral (ground z) a
  refine ⟨X^k-p,monic_X_pow_sub d,?_⟩
  change aeval a (X^k-p)=0
  simp only [p,map_sub,map_pow,aeval_X,map_sum,aeval_monomial,sub_eq_zero]
  exact e

theorem Bounded.here (h:Bounded z N a) : a∈ring z := by
  obtain ⟨k,_,c,u,e⟩ := h
  exact equation c (fun i => upper (u i)) e

theorem Bounded.opposite (h:Bounded z N a) (e:z≠0) : a/z^N∈ring z⁻¹ := by
  obtain ⟨k,_,c,u,r⟩ := h
  let b : Fin k→L := fun i => (c i/z^N)*(z⁻¹^N)^(k-(i.val+1))
  have t (i) : b i∈ground z⁻¹ :=
    (ground z⁻¹).mul_mem (upper (divide e (u i))) ((ground z⁻¹).pow_mem (upper (basic le_rfl)) _)
  refine equation b t ?_
  rw [div_pow,r,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have n : (z^N)^k = (z^N)^(k-(i.val+1)) * ((z^N)^i.val*z^N) := by
    rw [←pow_succ,←pow_add,Nat.sub_add_cancel i.isLt]
  rw [n,div_pow]
  unfold b
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring
end SharpPeriods.DeligneCurveEquation


end

/-! ## A uniform bound on finite sets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveEquation
open DeligneCurveField
variable {L:Type} [Field L] [Algebra ℂ L] {z:L}
theorem simultaneous (s:Finset L) (h:↑s⊆(ring z:Set L)) :
    ∃n,∀a∈s,Bounded z n a := by
  choose k hk using fun a:s => exists_bound (h a.prop)
  refine ⟨Finset.univ.sup k,fun a ha => (hk ⟨a,ha⟩).larger (Finset.le_sup (Finset.mem_univ _))⟩

structure Claims : Prop where
  clear : ∀(L:Type) [Field L] [Algebra ℂ L] (z:L) (s:Finset L),z≠0 → (↑s⊆(ring z:Set L)) →
    ∃n,∀N≥n,∀a∈s,Bounded z N a ∧ a/z^N∈ring z⁻¹
theorem verified : Claims := by
  constructor
  intro L _ _ z s hz h
  obtain ⟨n,t⟩ := simultaneous s h
  exact ⟨n,fun _ e a ha => ⟨(t a ha).larger e,((t a ha).larger e).opposite hz⟩⟩
end SharpPeriods.DeligneCurveEquation
