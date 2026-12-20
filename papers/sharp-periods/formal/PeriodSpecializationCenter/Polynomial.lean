module

public import PeriodSpecializationCenter.Reduction

@[expose] public section

/-!
# Polynomial invariance in characteristic p
-/

namespace SharpPeriods.SpecializationCenter

open AlgebraicBundleGrowth Function

set_option autoImplicit false

noncomputable section

/-!
## Powers of operator expressions
-/

section cPow

namespace Expr

variable {K ι M : Type} [Field K] [AddCommGroup M] [Module K M] (s : Expr K ι)

def pow : ℕ → Expr K ι
  | 0 => .C 1
  | k+1 => (pow k).mul s

@[simp] theorem poly_pow (k : ℕ) : (s.pow k).poly = s.poly^k := by
  induction k with
  | zero => simp [pow,poly]
  | succ k ih => simp only [pow,poly,ih,pow_succ]

theorem op_pow (d : ι → Module.End K M) (p k : ℕ) : (s.pow k).op d p = s.op d p ^ k := by
  induction k with
  | zero => simp [pow,op]
  | succ k ih => simp only [pow,op,ih,pow_succ]

theorem defined_pow {R : Subring K} (hs : s.defined R) (k : ℕ) : (s.pow k).defined R := by
  induction k with
  | zero => simp [pow]
  | succ k ih => exact (defined_mul _ _).mpr ⟨ih,hs⟩

theorem defined_rename {R : Subring K} {τ : Type} (e : ι → τ) :
    (s.rename e).defined R ↔ s.defined R := by
  unfold rename
  induction s <;> simp [subst, *]

end Expr

end cPow

/-!
## Commutative algebra of Frobenius coordinates
-/

section cAdjoin

namespace Reduction

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M}
  {R : Subring K} {L : Submodule R M} (h : Stable P R L) (p : ℕ)

def center := Algebra.adjoin R (Set.range fun i => action h p i ^ p)

instance : IsMulCommutative (center h p) := Algebra.isMulCommutative_adjoin R (by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
  exact (commute h p i j).pow_left p)

open scoped IsMulCommutative

def generator (i : Symbol n) : center h p := ⟨_,Algebra.subset_adjoin (Set.mem_range_self i)⟩

def raise (hp : p.Prime) : center h p →+* center h p where
  toFun a := a^p
  map_one' := one_pow p
  map_mul' _ _ := mul_pow _ _ _
  map_zero' := zero_pow hp.ne_zero
  map_add' a b := by
    nontriviality center h p
    have : Fact p.Prime := ⟨hp⟩
    have : CharP (center h p) p := (CharP.charP_iff_prime_eq_zero hp).mpr (Subtype.ext (natCast L p))
    exact (frobenius _ p).map_add a b

def evaluate (hp : p.Prime) : MvPolynomial (Symbol n) R →+* center h p :=
  MvPolynomial.eval₂Hom ((raise h p hp).comp (algebraMap R (center h p))) (generator h p)

end Reduction

end cAdjoin

/-!
## Polynomial invariance in characteristic p
-/

section cEvaluate

namespace Reduction

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K n M}
  {R : Subring K} {L : Submodule R M} (h : Stable P R L) (p : ℕ) (hp : p.Prime)

open scoped IsMulCommutative

theorem identify (s : Expr K (Symbol n)) (hs : s.defined R) :
    ∃ f : MvPolynomial (Symbol n) R,
      MvPolynomial.map R.subtype f = s.poly ∧ (evaluate h p hp f).val = value h p s hs := by
  induction s with
  | C c =>
    let a : R := ⟨c,(Expr.defined_C c).mp hs⟩
    refine ⟨MvPolynomial.C a,by rw [MvPolynomial.map_C]; rfl,?_⟩
    rw [constant h p a hs]
    change (MvPolynomial.eval₂ _ _ (MvPolynomial.C a) : center h p).val = _
    rw [MvPolynomial.eval₂_C]
    exact (map_pow (algebraMap R (Module.End R (Space L p))) a p).symm
  | X i =>
    refine ⟨MvPolynomial.X i,by rw [MvPolynomial.map_X]; rfl,?_⟩
    rw [variable']
    change (MvPolynomial.eval₂ _ _ (MvPolynomial.X i) : center h p).val = _
    rw [MvPolynomial.eval₂_X]
    rfl
  | add s t u v =>
    obtain ⟨a,b⟩ := (Expr.defined_add s t).mp hs
    obtain ⟨f,hf,he⟩ := u a
    obtain ⟨g,hg,ht⟩ := v b
    exact ⟨f+g,by rw [map_add,hf,hg]; rfl,by rw [add h p a b,map_add,← he,← ht]; rfl⟩
  | mul s t u v =>
    obtain ⟨a,b⟩ := (Expr.defined_mul s t).mp hs
    obtain ⟨f,hf,he⟩ := u a
    obtain ⟨g,hg,ht⟩ := v b
    exact ⟨f*g,by rw [map_mul,hf,hg]; rfl,by rw [mul h p a b,map_mul,← he,← ht]; rfl⟩

include hp in
theorem equal {s t : Expr K (Symbol n)} (hs : s.defined R) (ht : t.defined R) (he : s.poly = t.poly) :
    value h p s hs = value h p t ht := by
  obtain ⟨f,hf,e⟩ := identify h p hp s hs
  obtain ⟨g,hg,d⟩ := identify h p hp t ht
  have eq : f = g := MvPolynomial.map_injective R.subtype Subtype.val_injective (hf.trans (he.trans hg.symm))
  rw [← e,← d,eq]

end Reduction

end cEvaluate

end
end SharpPeriods.SpecializationCenter
