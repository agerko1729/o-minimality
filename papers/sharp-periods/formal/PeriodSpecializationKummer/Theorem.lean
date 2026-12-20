module

public import PeriodSpecializationKummer.Eigen

@[expose] public section

/-!
# Euler exponents of an arithmetic Weyl module on the line
-/

namespace SharpPeriods.SpecializationKummer

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## A one-coordinate relation with scalar coefficients
-/

section uRelation

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (P : Weyl K 1 M)

theorem representation (g : MvPolynomial (Fin 1) K) (hg : g ≠ 0) :
    ∃ f : Polynomial K, f ≠ 0 ∧ g = ∑ i ∈ f.support, MvPolynomial.C (f.coeff i) * MvPolynomial.X 0 ^ i := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  let f := e g
  have hx : e (MvPolynomial.X 0) = Polynomial.X := by rw [MvPolynomial.uniqueAlgEquiv_apply,MvPolynomial.eval₂_X]
  have hc (a : K) : e (MvPolynomial.C a) = Polynomial.C a := e.commutes a
  refine ⟨f,fun h => hg (e.injective (h.trans (map_zero _).symm)),e.injective ?_⟩
  simp only [map_sum,map_mul,map_pow,hx,hc]
  exact f.as_sum_support_C_mul_X_pow

theorem relation (h : Criterion P) : ∃ (f : Polynomial K) (k : ℕ), f ≠ 0 ∧
    ∀ v : M, ∃ J : Model P, ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∃ w ∈ J.L,
      ∑ i ∈ f.support, f.coeff i ^ p • (P.x 0 ^ (p*i)) ((P.x 0 ^ (p*k)) ((P.d 0 ^ (p*k)) v)) = p • w := by
  obtain ⟨s,k,hs,he⟩ := h.single 0
  obtain ⟨f,hf,ht⟩ := representation s.poly hs
  let x : Expr K (Symbol 1) := .X (.inl 0)
  let d : Expr K (Symbol 1) := .X (.inr 0)
  let a := fun i => (((Expr.C (f.coeff i)).mul (x.pow i)).mul (x.pow k)).mul (d.pow k)
  obtain ⟨q,hq,hu⟩ := SpecializationPush.sum f.support a P.action
  have hh : Vanishes P q := by
    apply (he.left (x.pow k)).congr
    rw [hq]
    simp only [a,Expr.poly,Expr.poly_pow,Expr.poly_rename,ht,map_sum,map_mul,map_pow,
      MvPolynomial.rename_C,MvPolynomial.rename_X,x,d,← Finset.sum_mul]
    rw [← mul_assoc,mul_comm (MvPolynomial.X _ ^ k)]
  refine ⟨f,k,hf,fun v => ?_⟩
  obtain ⟨J,hj⟩ := hh v
  refine ⟨J,hj.mono fun p hp hpr => ?_⟩
  obtain ⟨w,hw,hw'⟩ := hp hpr
  refine ⟨w,hw,?_⟩
  rw [← hw',hu p hpr.ne_zero,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp only [a,x,d,Expr.op,Expr.op_pow,pow_mul,Module.End.mul_apply,LinearMap.smul_apply,Module.End.one_apply]
  rfl

end uRelation

/-!
## Reading an independent coefficient integrally
-/

section uCoeff

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] (q : ℤ → M) (hq : LinearIndependent K q)
include hq

theorem dual (j : ℤ) : ∃ L : M →ₗ[K] K, ∀ i, L (q i) = if i=j then 1 else 0 := by
  let f := Finsupp.linearCombination K q
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hq)
  refine ⟨(Finsupp.lapply j).comp g,fun i => ?_⟩
  have he := DFunLike.congr_fun hg (Finsupp.single i 1)
  simp only [LinearMap.comp_apply,LinearMap.id_apply,f,Finsupp.linearCombination_single,one_smul] at he
  change g (q i) j = _
  rw [he,Finsupp.single_apply]

theorem coeff {R : Subring K} {w : M} (hw : w ∈ Submodule.span R (Set.range q))
    {p : ℕ} (hp : 0 < p) (I : Finset ℕ) (a : ℕ → K)
    (he : ∑ i ∈ I, a i • q (↑(p*i)) = p • w) {j : ℕ} (hj : j ∈ I) :
    ∃ c : R, a j = p • (c : K) := by
  obtain ⟨g,hg⟩ := dual q hq (p*j:ℕ)
  have h (v : M) (hv : v ∈ Submodule.span R (Set.range q)) : g v ∈ R := by
    induction hv using Submodule.span_induction with
    | mem _ hx => obtain ⟨i,rfl⟩ := hx; rw [hg]; split <;> simp
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
    | smul c x _ ih => change g ((c : K) • x) ∈ R; rw [map_smul]; exact R.mul_mem c.prop ih
  have he' := congrArg g he
  rw [map_sum,Finset.sum_eq_single j,map_smul,hg,ite_eq_left rfl,smul_eq_mul,mul_one,map_nsmul] at he'
  · exact ⟨⟨g w,h w hw⟩,he'⟩
  · intro i _ hi
    have hh : ((p*i:ℕ):ℤ) ≠ (p*j:ℕ) := fun eq => hi (Nat.eq_of_mul_eq_mul_left hp (Nat.cast_injective eq))
    rw [map_smul,hg,ite_eq_right hh,smul_zero]
  · exact fun h => (h hj).elim

end uCoeff

/-!
## Divisibility of the falling factorial of an Euler exponent
-/

section uDiv

open scoped Classical
variable {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M] (P : Weyl K 1 M)
  (hp : Criterion P) {b : K} {v : M} (h : (pair P).E v = b • v) (hv : v ≠ 0) (hb : ∀ i : ℤ, b ≠ i)
include hp h hv hb

theorem divisible : ∃ R : Subring K, Arithmetic.Generated R ∧ b ∈ R ∧
    ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∃ (j : ℕ) (c : R), product b j = p • (c : K) := by
  obtain ⟨f,k,hf,ht⟩ := relation P hp
  obtain ⟨j,hj⟩ := Polynomial.support_nonempty.mpr hf
  have hj' := Polynomial.mem_support_iff.mp hj
  obtain ⟨J,hh⟩ := ht v
  obtain ⟨R,hr,he,hu,hR⟩ := capture P h J {(f.coeff j)⁻¹}
  refine ⟨R,hr,he,hh.mono fun p hh' hp => ?_⟩
  obtain ⟨w,hw,he'⟩ := hh' hp
  let a := fun i => (f.coeff i)^p * product b (p*k)
  have hl : ∑ i ∈ f.support, a i • family P v (↑(p*i)) = p • w := by
    rw [← he']
    apply Finset.sum_congr rfl
    intro i _
    change a i • ((pair P).X^(p*i)) v =
      _ • ((pair P).X^(p*i)) (((pair P).X^(p*k)) (((pair P).D^(p*k)) v))
    rw [cancel _ h,map_smul,← mul_smul]
  have hi : p • w ∈ cyclic P v := by
    rw [← hl]
    exact Submodule.sum_mem _ (fun _ _ => (cyclic P v).smul_mem _ (Submodule.subset_span (Set.mem_range_self _)))
  have hi' : w ∈ cyclic P v := by
    rw [← Nat.cast_smul_eq_nsmul K] at hi
    have hn : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    simpa only [inv_smul_smul₀ hn] using (cyclic P v).smul_mem (p:K)⁻¹ hi
  obtain ⟨c,hc⟩ := coeff (family P v) (independent _ h hv hb) (hR w hw hi') hp.pos _ a hl hj
  let d : R := ⟨(f.coeff j)⁻¹,hu _ (by simp)⟩
  refine ⟨p*k,d^p*c,?_⟩
  change product b (p*k) = p • (((f.coeff j)⁻¹)^p * (c:K))
  rw [← mul_smul_comm,← hc,show a j = _ from rfl,← mul_assoc,← mul_pow,inv_mul_cancel₀ hj',one_pow,one_mul]

end uDiv

/-!
## Rationality from every residual field
-/

section uRational

variable {K : Type} [Field K] [CharZero K] {R : Subring K} (z : R) (hr : Arithmetic.Generated R)

include hr in
theorem fixed (h : ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∃ (j : ℕ) (c : R), product (z:K) j = p • (c:K)) :
    ∃ q : ℚ, (z:K) = q := by
  refine Split.rational hr (h.mono fun p hh hp F _ f he => ?_)
  obtain ⟨j,c,hc⟩ := hh hp
  have ht : ∏ i ∈ Finset.range j, (z-i) = p • c := by
    apply R.subtype_injective
    simp only [map_prod,map_sub,map_natCast,map_nsmul]
    exact hc
  have hd := congrArg f ht
  simp only [map_prod,map_sub,map_natCast,map_mul,nsmul_eq_mul,he,zero_mul] at hd
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hd
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr he
  rw [sub_eq_zero.mp hi]
  exact map_natCast (frobenius F p) i

variable {M : Type} [AddCommGroup M] [Module K M] (P : Weyl K 1 M) (h : Criterion P) {b : K}
include h

theorem rational (he : (P.x 0 * P.d 0).HasEigenvalue b) : ∃ q : ℚ, b = q := by
  by_cases hb : ∃ j : ℤ, b = j
  · obtain ⟨j,rfl⟩ := hb
    exact ⟨j,(Rat.cast_intCast j).symm⟩
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  obtain ⟨S,hs,hu,ha⟩ := divisible P h hv.apply_eq_smul hv.2 (not_exists.mp hb)
  exact fixed (⟨b,hu⟩ : S) hs ha

end uRational

/-!
## Euler exponents of an arithmetic Weyl module on the line
-/

section uClaims

structure Claims : Prop where
  rational : ∀ (K M : Type) [Field K] [CharZero K] [AddCommGroup M] [Module K M] (P : Weyl K 1 M),
    Criterion P → ∀ b : K, (P.x 0 * P.d 0).HasEigenvalue b → ∃ q : ℚ, b = q

theorem verified : Claims where
  rational _ _ _ _ _ _ P h _ he := rational P h he

end uClaims

end
end SharpPeriods.SpecializationKummer
