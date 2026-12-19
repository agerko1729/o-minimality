module

public import PeriodProj.Overlaps

@[expose] public section

/-!
# Embedding ordinary homogeneous fractions into the ratio algebra
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {ι : Type*} [LinearOrder ι] (A : Type*) [CommRing A] {R : Type*} [CommRing R]
  [Algebra A R] (p : ι → R) {S T U : Face ι}

def pulled (S : Face ι) : Poly ι A →ₐ[A] Loc p S :=
  (IsScalarTower.toAlgHom A R _).comp (aeval p)

def normalized (S : Face ι) : Poly ι A →ₐ[A] Loc p S :=
  (chart A p S).val.comp ((atlas A p).eval S)

theorem scale_monomial (S : Face ι) (t : ι →₀ ℕ) (a : A) :
    pulled A p S (monomial t a) = coord p S (pivot S) ^ t.degree * normalized A p S (monomial t a) := by
  let c := coord p S (pivot S)
  have he (i : ι) : coord p S i = c * (affine A p S i).val :=
    (clear p S i _ (pivot_mem S)).symm.trans (mul_comm _ _)
  have hp : (∏ i ∈ t.support, coord p S i ^ t i) =
      c ^ t.degree * (∏ i ∈ t.support, (affine A p S i).val ^ t i) := by
    conv_lhs => enter [2,i]; rw [he,mul_pow]
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
    rfl
  simp only [pulled,normalized,AlgHom.comp_apply,Space.eval,aeval_monomial,Finsupp.prod,
    map_mul,map_prod,map_pow,AlgHom.commutes]
  change algebraMap A _ a * (∏ i ∈ t.support, coord p S i ^ t i) =
    c ^ t.degree * (algebraMap A _ a * (∏ i ∈ t.support, (affine A p S i).val ^ t i))
  rw [hp,mul_left_comm]

theorem scale (S : Face ι) (r : Poly ι A) (n : ℕ) (h : r ∈ forms ι A n) :
    pulled A p S r = coord p S (pivot S)^n * normalized A p S r := by
  rw [r.as_sum]
  simp only [map_sum,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [scale_monomial,Int.natCast_inj.mp ((mem_forms _ r).mp h t (mem_support_iff.mp ht))]

theorem degree_mem (S : Face ι) (k : ℕ) (r : Poly ι A) (h : r ∈ forms ι A (↑(k*S.val.card):ℤ))
    (x : Loc p S) (he : incl p S (prodAt p S.val)^k * x = pulled A p S r) :
    x ∈ chart A p S := by
  let u := (atlas A p).factor S S
  let y := (atlas A p).eval S r
  have hu : IsUnit (u^k) := ((atlas A p).unit_factor _ _ le_rfl).pow k
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have hm : u.val^k * x = y.val := by
    apply ((unit p S (pivot_mem S)).pow (k * S.val.card)).mul_left_cancel
    rw [← mul_assoc,mul_comm k,pow_mul,← mul_pow,mul_comm (coord _ _ _ ^ _),factor_eq,he]
    rw [← pow_mul,mul_comm _ k]
    exact scale A p S r (k * S.val.card) h
  have hi : u.val^k * v.val = 1 := congrArg Subtype.val hv
  have ht : x = (v*y).val := by
    change x = v.val * y.val
    rw [← hm,← mul_assoc,mul_comm v.val,hi,one_mul]
  rw [ht]
  exact (v*y).prop

end SharpPeriods.Proj
