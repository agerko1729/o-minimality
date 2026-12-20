module

public import PeriodAlgebraicBundlePush.Symbols
public import PeriodSpecializationTails.Theorem

@[expose] public section

/-!
# Uniform coefficient rings for the two operator relations
-/

namespace SharpPeriods.SpecializationPush

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Sums of ordered operator expressions
-/

section pSum

variable {K M ι : Type} [Field K] [AddCommGroup M] [Module K M]

theorem sum {α : Type} (I : Finset α) (s : α → Expr K ι) (d : ι → Module.End K M) :
    ∃ t : Expr K ι, t.poly = ∑ i ∈ I, (s i).poly ∧
      ∀ p : ℕ, p ≠ 0 → t.op d p = ∑ i ∈ I, (s i).op d p := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨.C 0,by simp [Expr.poly],fun _ h => by simp [Expr.op,h]⟩
  | insert i I hi ih =>
    obtain ⟨t,ht,he⟩ := ih
    exact ⟨(s i).add t,by rw [Expr.poly,ht,Finset.sum_insert hi],
      fun p h => by rw [Expr.op,he p h,Finset.sum_insert hi]⟩

variable {n : ℕ} (P : Weyl K (n+1) M)

def move : Symbol n → Symbol (n+1) := Sum.map Fin.succ Fin.succ

theorem lift_action : P.action ∘ move = P.tail.action := by funext i; cases i <;> rfl

theorem lift_weight : weight ∘ (move : Symbol n → Symbol (n+1)) = weight := by
  funext i
  cases i <;> rfl

theorem compose {N : Type} [AddCommGroup N] [Module K N] {d : ι → Module.End K M} {e : ι → Module.End K N}
    (f : M →ₗ[K] N) (he : ∀ i v, e i (f v) = f (d i v)) (s : Expr K ι) (p : ℕ) (v : M) :
    s.op e p (f v) = f (s.op d p v) := by
  induction s generalizing v with
  | C _ => simp [Expr.op]
  | X i =>
    change (e i^p) (f v) = f ((d i^p) v)
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,he]
  | add _ _ ha hb => simp only [Expr.op,LinearMap.add_apply,ha,hb,map_add]
  | mul _ _ ha hb => simp only [Expr.op,Module.End.mul_apply,hb,ha]

end pSum

/-!
## Conic relations along one axis with homogeneous horizontal coefficients
-/

section pRelation

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  (P : Weyl K (n+1) M) (e : Fin (n+1) → Symbol n) (y : Symbol (n+1))

structure Relation where
  I : Finset ℕ
  ne : I.Nonempty
  q : ℕ → Expr K (Fin (n+1))
  nz : ∀ i ∈ I, (q i).poly ≠ 0
  homogeneous : ∀ i ∈ I, ∃ k, MvPolynomial.IsWeightedHomogeneous (weight ∘ e) (q i).poly k
  equation : ∀ v : M, ∃ J : Model P, ∀ᶠ p : ℕ in Filter.atTop, p.Prime → ∃ w ∈ J.L,
    ∑ j ∈ I, (P.action y ^ (p*j)) (((q j).rename e).op P.tail.action p v) = p • w

theorem relation (h : Criterion P) : Nonempty (Relation P e y) := by
  let u : Fin (n+2) → Symbol (n+1) := Fin.cons y (move ∘ e)
  obtain ⟨f,k,hf,hk,ha⟩ := (criterion_iff P).mp h u
  let g := Expansion.expand f
  choose q hq using fun j => Expr.surjective (g.coeff j)
  let b := fun j => ((Expr.X y).pow j).mul ((q j).rename (move ∘ e))
  obtain ⟨s,hs,hp⟩ := sum g.support b P.action
  have he : s.poly = MvPolynomial.rename u f := by
    rw [hs,show u = Fin.cons y (move ∘ e) from rfl,Expansion.mapped]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b,Expr.poly,Expr.poly_pow,Expr.poly_rename,hq,g,mul_comm]
  have hv := (mem_ideal P s).mp (he.symm ▸ ha)
  have ht : (weight ∘ u) ∘ Fin.succ = weight ∘ e := by
    funext i
    simp only [comp_apply,u,Fin.cons_succ]
    exact congrFun lift_weight _
  refine ⟨⟨g.support,Expansion.nonempty f hf,q,fun j h => (hq j).symm ▸ Polynomial.mem_support_iff.mp h,
    fun j _ => ⟨k-j*weight y,?_⟩,fun v => ?_⟩⟩
  · rw [hq,← ht]
    exact Expansion.homogeneous hk j
  · obtain ⟨J,hj⟩ := hv v
    refine ⟨J,hj.mono fun p he hpr => ?_⟩
    obtain ⟨w,hw,hr⟩ := he hpr
    refine ⟨w,hw,?_⟩
    rw [← hr,hp p hpr.ne_zero,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    simp only [b,Expr.op,Expr.op_pow,Expr.op_rename,← comp_assoc,lift_action,pow_mul,Module.End.mul_apply]

end pRelation

/-!
## Uniform coefficient rings for the two operator relations
-/

section pCoeffs

open scoped Classical

namespace Relation

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K (n+1) M} {e : Fin (n+1) → Symbol n} {y : Symbol (n+1)} (r : Relation P e y)

def a (j : ℕ) := (r.q j).rename e

def coefficients := r.I.biUnion fun j => (r.a j).coeffs

theorem defined {R : Subring K} (h : ∀ c ∈ r.coefficients, c ∈ R) {j : ℕ} (hj : j ∈ r.I) :
    (r.a j).defined R := fun _ he => h _ (Finset.mem_biUnion.mpr ⟨j,hj,he⟩)

def holds (v : M) (J : Model P) (p : ℕ) : Prop :=
  ∃ w ∈ J.L, ∑ j ∈ r.I, (P.action y ^ (p*j)) ((r.a j).op P.tail.action p v) = p • w

theorem enlarge (v : M) {J L : Model P} (h : Contains P J L) {p : ℕ} (hp : r.holds v L p) :
    r.holds v J p := by
  obtain ⟨w,hw,he⟩ := hp
  exact ⟨w,h.2 hw,he⟩

theorem both {z : Symbol (n+1)} (s : Relation P e z) (v : M) :
    ∃ J : Model P, v ∈ J.L ∧ (∀ c ∈ r.coefficients, c ∈ J.R) ∧ (∀ c ∈ s.coefficients, c ∈ J.R) ∧
      ∀ᶠ p : ℕ in Filter.atTop, p.Prime → r.holds v J p ∧ s.holds v J p := by
  obtain ⟨L,hl⟩ := r.equation v
  obtain ⟨T,ht⟩ := s.equation v
  obtain ⟨J,hc,hv,hj⟩ := collect P (r.coefficients ∪ s.coefficients) {v} {L,T}
  exact ⟨J,hv v (by simp),fun c he => hc c (Finset.mem_union_left _ he),
    fun c he => hc c (Finset.mem_union_right _ he),(hl.and ht).mono fun p hp hpr =>
      ⟨r.enlarge v (hj L (by simp)) (hp.1 hpr),s.enlarge v (hj T (by simp)) (hp.2 hpr)⟩⟩

end Relation

end pCoeffs

end
end SharpPeriods.SpecializationPush
