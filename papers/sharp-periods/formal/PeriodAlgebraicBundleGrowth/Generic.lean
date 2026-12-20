module

public import PeriodAlgebraicBundleGrowth.FirstOrder
public import Mathlib.RingTheory.Localization.Module
public import PeriodAlgebraicBundleGrowth.Affine

@[expose] public section

/-! # Independent coordinate monomials in a module -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Generic

open Polynomials
variable {K R M : Type} [Field K] [CommRing R] [Algebra K R] [AddCommGroup M]
    [Module K M] [Module R M] [IsScalarTower K R M] {n r : ℕ}

def exponent {k : ℕ} (b : Cube n k) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (b i).val)

theorem exponent_injective {k : ℕ} : Injective (exponent (n := n) (k := k)) := by
  intro a b h
  funext i
  exact Fin.ext (DFunLike.congr_fun h i)

variable (t : Fin n → R) (h : Injective (MvPolynomial.aeval (R := K) t))

theorem monomial {k : ℕ} (v : Cube n k) :
    MvPolynomial.aeval t (MvPolynomial.monomial (exponent v) (1:K)) = power t v := by
  rw [MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_one,one_mul,map_prod,map_pow,MvPolynomial.aeval_X]
  rfl

include h in
theorem powers (k : ℕ) : LinearIndependent K (power t (k := k)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have he : ∑ i, a i • MvPolynomial.monomial (exponent i) (1:K) = 0 := by
    apply h
    simpa only [map_sum,map_smul,map_zero,monomial] using ha
  have hz := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff (exponent j)) he
  simpa [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial,exponent_injective.eq_iff] using hz

include h in
theorem independent {v : Fin r → M} (hv : LinearIndependent R v) (k : ℕ) :
    LinearIndependent K (cube t v k) := by
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  let c := fun i => ∑ l : Cube n k, a (l,i) • power t l
  have hc : ∑ i, c i • v i = 0 := by
    rw [Fintype.sum_prod_type,Finset.sum_comm] at ha
    simpa only [c,Finset.sum_smul,smul_assoc,cube] using ha
  have e := Fintype.linearIndependent_iff.mp hv _ hc j.2
  exact Fintype.linearIndependent_iff.mp (powers t h k) _ e j.1

variable {V : Tower K M} (ht : ∀ i, V.Steps 1 (mult K (t i)))

include ht in
theorem product (k : ℕ) (b : Cube n k) (s : Finset (Fin n)) :
    V.Steps (k*s.card) (mult K (∏ i ∈ s, t i ^ (b i).val)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h : mult (M := M) K (1:R) = 1 := LinearMap.ext (one_smul R)
    simp only [Finset.card_empty,mul_zero,Finset.prod_empty,h]
    exact Tower.Steps.one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_succ]
    have he (p q : R) : mult (M := M) K (p*q) = mult K p * mult K q := LinearMap.ext fun _ => mul_smul _ _ _
    have ep (l : ℕ) : mult (M := M) K (t i ^ l) = mult K (t i)^l := by
      induction l with
      | zero => rw [pow_zero,pow_zero]; exact LinearMap.ext (one_smul R)
      | succ l ih' => rw [pow_succ,pow_succ,he,ih']
    rw [he,ep]
    exact (((ht i).pow _).mono (Nat.le_of_lt_succ (b i).isLt)).mul ih

include ht h in
theorem rank_bound {v : Fin r → M} (hv : LinearIndependent R v) (hV : V.Exhausts)
    {C : ℕ} (hC : V.Bounded n C) : r ≤ C*(n+1)^n := by
  choose k hk using fun i => hV (v i)
  let d := Finset.univ.sup k
  let L := V.F (d+d*n)
  have he (j) : cube t v d j ∈ L := by
    have e := product t ht d j.1 Finset.univ
    rw [Finset.card_fin] at e
    exact e d _ (V.mono (Finset.le_sup (Finset.mem_univ j.2)) (hk j.2))
  let b := fun j => (⟨_,he j⟩ : L)
  have hi : LinearIndependent K b := LinearIndependent.of_comp L.subtype (independent t h hv d)
  have hdim := hi.fintype_card_le_finrank.trans (hC (d+d*n))
  have hc : Fintype.card (Cube n d × Fin r) = r*(d+1)^n := by simp [Cube,mul_comm]
  rw [hc] at hdim
  have hb : d+d*n+1 ≤ (n+1)*(d+1) := by
    rw [add_mul,mul_add,mul_comm n d,one_mul,mul_one]
    omega
  have hz := hdim.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb n))
  rw [mul_pow,← mul_assoc] at hz
  exact Nat.le_of_mul_le_mul_right hz (Nat.pow_pos (Nat.succ_pos _))

end SharpPeriods.AlgebraicBundleGrowth.Generic


end

/-! ## Finite rank over the fraction field from polynomial growth -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Generic

variable {R L M N : Type} [CommRing R] [Field L] [Algebra R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module L N] [IsScalarTower R L N] (f : M →ₗ[R] N)

theorem finite_image (hi : Injective (algebraMap R L)) (hs : Submodule.span L (range f) = ⊤) (d : ℕ)
    (h : ∀ r (v : Fin r → M), LinearIndependent R v → r ≤ d) : Module.Finite L N := by
  by_contra e
  have he : ∀ r, ∃ v : Fin r → M, LinearIndependent L (f ∘ v) := by
    intro r
    induction r with
    | zero => exact ⟨Fin.elim0,linearIndependent_empty_type⟩
    | succ r ih =>
      obtain ⟨v,hv⟩ := ih
      let T := Submodule.span L (range (f ∘ v))
      have ht : T ≠ ⊤ := fun h => e ⟨h ▸ Submodule.fg_span (finite_range (f ∘ v))⟩
      have hg : ∃ a, f a ∉ T := by
        by_contra! he
        exact ht (top_unique (hs ▸ Submodule.span_le.mpr (range_subset_iff.mpr he)))
      obtain ⟨a,ha⟩ := hg
      refine ⟨Fin.cons a v,?_⟩
      have hy : f ∘ Fin.cons a v = Fin.cons (f a) (f ∘ v) := by
        funext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      rw [hy]
      exact hv.finCons ha
  obtain ⟨v,hv⟩ := he (d+1)
  have hg : Injective (fun r : R => r • (1:L)) := by simpa only [Algebra.smul_def,mul_one] using hi
  exact (Nat.lt_succ_self d).not_ge (h _ _ (LinearIndependent.of_comp f (hv.restrict_scalars hg)))

variable [IsFractionRing R L] [IsLocalizedModule (nonZeroDivisors R) f]

theorem spans : Submodule.span L (range f) = ⊤ := by
  let U := Submodule.span L (range f)
  apply top_unique
  intro v _
  obtain ⟨⟨u,c⟩,h⟩ := IsLocalizedModule.surj (nonZeroDivisors R) f v
  let t := algebraMap R L c.val
  have ht : t ≠ 0 := (IsLocalization.map_units L c).ne_zero
  have he : t • v = f u := by rw [show t = algebraMap R L c.val from rfl,IsScalarTower.algebraMap_smul]; exact h
  rw [← inv_smul_smul₀ ht v,he]
  exact U.smul_mem _ (Submodule.subset_span (mem_range_self _))

variable {K : Type} [Field K] [Algebra K R] [Module K M] [IsScalarTower K R M]
    {n : ℕ} {P : Weyl K n M} {t : Fin n → R}

include f in
theorem rank_finite (hg : Injective (MvPolynomial.aeval (R := K) t))
    (hx : ∀ i, P.x i = Polynomials.mult K (t i)) (hp : P.Holonomic) : Module.Finite L N := by
  obtain ⟨V,C,hV,hA,hC⟩ := hp
  have ht (i) : V.Steps 1 (Polynomials.mult K (t i)) := by rw [← hx i]; exact hA (.inl i)
  exact finite_image f (IsFractionRing.injective R L) (spans f) _ fun _ _ hv => rank_bound t hg ht hv hV hC

end SharpPeriods.AlgebraicBundleGrowth.Generic


end

/-! ## Generic finiteness for affine connections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleGrowth.Affine

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M] [Module ℂ M]
    [IsScalarTower ℂ R M] (F : FormalConnection.Flat R M)
    {n : ℕ} {u : Fin n → R} {d : Fin n → Derivation ℂ R R} (c : Variation.Coordinates u d)
    [Nontrivial R] [Algebra.Smooth ℂ R]

include c in
theorem independent : Injective (MvPolynomial.aeval (R := ℂ) u) := by
  let A := MvPolynomial (Fin n) ℂ
  let f : A →ₐ[ℂ] R := MvPolynomial.aeval u
  let _ := f.toRingHom.toAlgebra
  have _ : Algebra.Etale A R := RingHom.etale_algebraMap.mp (SpecializationModules.etale c)
  have _ : Module.IsTorsionFree A R := Module.Flat.isTorsionFree
  exact FaithfulSMul.algebraMap_injective A R

variable (L : Type) [Field L] [Algebra R L] [IsFractionRing R L] {N : Type} [AddCommGroup N]
    [Module R N] [Module L N] [IsScalarTower R L N] (f : M →ₗ[R] N)
    [IsLocalizedModule (nonZeroDivisors R) f]

include f in
theorem generic (h : (action F c).Holonomic) : Module.Finite L N :=
  Generic.rank_finite f (independent c) (fun _ => rfl) h

omit [Nontrivial R] [Algebra.Smooth ℂ R] in
/-- Every submodule closed under the coordinate fields and
containing a certain finite set is the whole module. -/
theorem generated (h : (action F c).Holonomic) :
    ∃ s : Finset M, ∀ N : Submodule R M, (↑s : Set M) ⊆ N →
      (∀ i v, v ∈ N → F.apply (d i) v ∈ N) → N = ⊤ := by
  obtain ⟨A,⟨s,hs⟩,hh⟩ := h.finite
  refine ⟨s,fun T ht hu => ?_⟩
  let P := action F c
  let S := T.restrictScalars ℂ
  have ha : P.Stable S := by
    rintro (i|i) v hv
    · exact T.smul_mem (u i) hv
    exact hu i v hv
  have hx : A ≤ S := hs ▸ Submodule.span_le.mpr ht
  have hy : ⊤ ≤ S := hh ▸ P.hull_le ha hx
  exact top_unique (fun _ _ => hy Submodule.mem_top)

end SharpPeriods.AlgebraicBundleGrowth.Affine
