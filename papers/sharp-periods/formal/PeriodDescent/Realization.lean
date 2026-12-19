module

public import PeriodContinuation.Principal
public import PeriodGeometry.ChartFlat
public import PeriodKatz.Theorem
public import PeriodNil.Model

@[expose] public section

/-!
# Clearing a common denominator
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## A finite frame for an integrable differential module
-/

section Module

open Matrix SharpPeriods.Lattice Horizontal.Principal

variable {K ι M : Type*} [Field K] [AddCommGroup M] [Module K M] {r : ℕ}

/-- Commuting lifts of the coordinate derivatives to a vector
space over a differential field. -/
structure Connection (D : Calculus K ι) (M : Type*) [AddCommGroup M] [Module K M] where
  op : ι → M →+ M
  product : ∀ i a x, op i (a • x) = D.diff i a • x + a • op i x
  commute : ∀ i j x, op i (op j x) = op j (op i x)

abbrev Basis (K M : Type*) [Field K] [AddCommGroup M] [Module K M] (r : ℕ) := M ≃ₗ[K] Row K r

def vec (E : Basis K M r) (a : Fin r) : M := E.symm (Pi.single a 1)

namespace Connection

variable {D : Calculus K ι} (B : Connection D M) (E : Basis K M r)

def matrix (i : ι) : Matrix (Fin r) (Fin r) K := fun a => E (B.op i (vec E a))

theorem action (i : ι) (x : M) : E (B.op i x) = D.row (B.matrix E) i (E x) := by
  generalize he : E x = y
  have h : x = E.symm y := by rw [← he,E.symm_apply_apply]
  subst x
  clear he
  have hy : y ∈ Submodule.span K (standards K r) := by
    rw [span_standards]
    exact fun b => ⟨_,rfl⟩
  induction hy using Submodule.span_induction with
  | mem _ h => obtain ⟨a,rfl⟩ := h; rw [D.acts_standard]; rfl
  | zero => simp
  | add u v _ _ hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]
  | smul a u _ hu => rw [map_smul,B.product,map_add,map_smul,map_smul,E.apply_symm_apply,hu,D.field_smul]

theorem iterate (i : ι) (k : ℕ) (x : M) :
    E ((B.op i)^[k] x) = (D.row (B.matrix E) i)^[k] (E x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',B.action,ih]

theorem commutes : D.CommutingRows (B.matrix E) := by
  intro i j y
  obtain ⟨x,rfl⟩ := E.surjective y
  rw [← B.action,← B.action,← B.action,← B.action,B.commute]

theorem flat : D.Flat (B.matrix E) := by
  intro i j a b
  have h := B.commutes E i j (Pi.single a 1)
  rw [D.acts_standard,D.acts_standard] at h
  exact congrFun h b

end Connection

end Module

/-!
## Realizing rational flat matrices on a principal open
-/

section Ordinary

open SharpLN.LN Boxes SharpPeriods.Lattice Horizontal Horizontal.Principal Matrix Exponential AlgebraicChart MvPolynomial

variable {n r : ℕ} (P : CPoly n) (C : Ordinary.Numerators n r)

def equation (i : Fin n) (x : Space n) : Mat r := fun a b => eval x (C i a b) / eval x P

theorem polynomial_flat (hp : P ≠ 0) (hf : ordinary.Flat (rationalMatrix P C)) (i j : Fin n) (a b : Fin r) :
    curvatureTerm P C i j a b = curvatureTerm P C j i a b := by
  let f := algebraMap (CPoly n) (FunctionField n)
  have hn : f P ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hp
  have he (t q : Fin n) :
      ordinary.diff t (rationalMatrix P C q a b) + (rationalMatrix P C q * rationalMatrix P C t) a b =
        f (curvatureTerm P C t q a b) / f P^2 := by
    simp only [curvatureTerm,map_add,map_sub,map_mul,map_sum,Matrix.mul_apply,rationalMatrix]
    rw [ordinary.quotient _ _ _ hn]
    simp only [f,ordinary_map,add_div,Finset.sum_div,div_mul_div_comm,pow_two]
  apply IsFractionRing.injective (CPoly n) (FunctionField n)
  exact (div_left_inj' (pow_ne_zero 2 hn)).mp ((he i j).symm.trans ((hf i j a b).trans (he j i)))

theorem analytic_flat (hp : P ≠ 0) (hf : ordinary.Flat (rationalMatrix P C)) :
    Flat (equation P C) {x | eval x P ≠ 0} := by
  intro x hx i j
  ext a b
  have he (t q : Fin n) : (dm t (equation P C q) x + equation P C q x * equation P C t x) a b =
      eval x (curvatureTerm P C t q a b) / eval x P^2 := by
    have hp' := eval_analytic (C q a b) x
    have hg := eval_analytic P x
    have hd := (slice_deriv hp'.differentiableAt t).div (slice_deriv hg.differentiableAt t)
      (by simpa only [Function.update_eq_self] using (show eval x P ≠ 0 from hx))
    have ht := direction_eq_of_slice (hp'.div hg hx).differentiableAt t hd
    simp only [Function.update_eq_self,direction_eval] at ht
    have hm : dm t (equation P C q) x a b = (eval x (pderiv t (C q a b)) * eval x P - eval x (C q a b) *
        eval x (pderiv t P)) / eval x P ^ 2 := ht
    simp only [curvatureTerm,map_add,map_sub,map_mul,map_sum,add_div,Finset.sum_div,Matrix.add_apply,
      Matrix.mul_apply,hm,equation,div_mul_div_comm,pow_two]
  rw [he,he,polynomial_flat P C hp hf]

def principal (hp : P ≠ 0) (hf : ordinary.Flat (rationalMatrix P C)) : Ordinary n r where
  base := {x | eval x P ≠ 0}
  isOpen := isOpen_ne_fun (continuous_eval P) continuous_const
  left := equation P C
  analytic i p q x hx := (eval_analytic (C i p q) x).div (eval_analytic P x) hx
  flat := analytic_flat P C hp hf

theorem on_principal (hp : P ≠ 0) (hf : ordinary.Flat (rationalMatrix P C)) :
    (principal P C hp hf).OnPrincipal P C := ⟨fun _ h => h,fun _ _ _ _ _ => rfl⟩

end Ordinary

/-!
## Global nilpotence and analytic regularity of a finite frame
-/

section Arithmetic

open SharpLN.LN Boxes Matrix SharpPeriods.Lattice Horizontal Horizontal.Principal
open scoped Classical

variable {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M] {D : Calculus K ι} {r n : ℕ}

namespace Connection

variable (B : Connection D M) (E : Basis K M r) (R : Subring K)

/-- Divisibility of the coordinate coefficients may be checked
in any common integral model. Stability of that model under
differentiation is unnecessary. -/
def Divisible := ∀ᶠ p : ℕ in atTop, p.Prime → ∀ i, ∃ k : ℕ, ∀ a b : Fin r, ∃ x ∈ R,
  E ((B.op i)^[p*k] (vec E a)) b = (p : K)*x

def Arithmetic := ∃ R, SharpPeriods.Arithmetic.Generated R ∧ B.Divisible E R

end Connection

variable {V : Type*} [AddCommGroup V] [Module (FunctionField n) V]
  (B : Connection (ordinary (n := n)) V) (E : Basis (FunctionField n) V r)
  (P : CPoly n) (C : Ordinary.Numerators n r)

/-- A common denominator and principal-open realization of the
connection matrix in a chosen basis. -/
structure Realization : Prop where
  nonzero : P ≠ 0
  matrix : rationalMatrix P C = B.matrix E

namespace Realization

variable {B E P C} (h : Realization B E P C)

include h in
theorem flat : ordinary.Flat (rationalMatrix P C) := h.matrix.symm ▸ B.flat E

def system := principal P C h.nonzero h.flat

theorem onPrincipal : h.system.OnPrincipal P C := on_principal P C h.nonzero h.flat

include h in
theorem nilModel (ha : B.Arithmetic E) : Nonempty (NilModel P C) := by
  obtain ⟨_,⟨s,rfl⟩,hs⟩ := ha
  let A := B.matrix E
  let w := Finset.univ.image (fun t : Fin n × Fin r × Fin r => A t.1 t.2.1 t.2.2)
  obtain ⟨y,hy,hv⟩ := Nil.model (s ∪ w)
  let T := Nil.Generate.close y
  have he : Subring.closure (s : Set (FunctionField n)) ≤ T := Subring.closure_le.mpr
    fun _ hz => hv (Finset.mem_union_left w hz)
  refine ⟨⟨T,⟨y,rfl⟩,hy,?_,?_⟩⟩
  · intro i a b
    rw [h.matrix]
    exact hv (Finset.mem_union_right s (Finset.mem_image.mpr ⟨(i,a,b),Finset.mem_univ _,rfl⟩))
  filter_upwards [hs] with p hS hp i
  obtain ⟨k,hk⟩ := hS hp i
  refine ⟨k,fun a b => ?_⟩
  obtain ⟨x,hx,hh⟩ := hk a b
  refine ⟨x,he hx,?_⟩
  simpa only [B.iterate,vec,LinearEquiv.apply_symm_apply,h.matrix] using hh

theorem uniform (ha : B.Arithmetic E) : Continuation.Uniform h.system P :=
  Continuation.principal (cover_of_nil h.nonzero h.onPrincipal (h.nilModel ha).some)

include h in
theorem fuchs (ha : B.Arithmetic E) (T : Alteration.Projective.Atlas P) : T.Fuchs C :=
  T.fuchs_of_nil h.nonzero h.onPrincipal (h.nilModel ha).some

end Realization

end Arithmetic

/-!
## Clearing a common denominator
-/

section Realize

open SharpLN.LN Boxes Matrix SharpPeriods.Lattice Horizontal Horizontal.Principal
open scoped Classical

variable {r n : ℕ}

def polyMap (n : ℕ) := algebraMap (CPoly n) (FunctionField n)

theorem denominator (s : Finset (FunctionField n)) :
    ∃ p : CPoly n, p ≠ 0 ∧ ∀ x ∈ s, ∃ a : CPoly n, polyMap n a = polyMap n p * x := by
  induction s using Finset.induction with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | insert y s _ ih =>
    obtain ⟨b,c,hc,he⟩ := IsFractionRing.div_surjective (CPoly n) y
    have hn : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hn' : polyMap n c ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr hn
    obtain ⟨p,hp,hs⟩ := ih
    refine ⟨p*c,mul_ne_zero hp hn,fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · refine ⟨p*b,?_⟩
      change polyMap n b / polyMap n c = _ at he
      rw [← he,map_mul,map_mul,mul_assoc,mul_div_cancel₀ _ hn']
    · obtain ⟨a,ha⟩ := hs _ hx
      exact ⟨a*c,by rw [map_mul,map_mul,ha,mul_right_comm]⟩

theorem exists_realization {V : Type*} [AddCommGroup V] [Module (FunctionField n) V]
    (B : Connection (ordinary (n := n)) V) (E : Basis (FunctionField n) V r) :
    ∃ P C, Realization B E P C := by
  let A := B.matrix E
  obtain ⟨P,hp,h⟩ := denominator (Finset.univ.image (fun t : Fin n × Fin r × Fin r => A t.1 t.2.1 t.2.2))
  have hi (i a b) : ∃ c, polyMap n c = polyMap n P * A i a b :=
    h _ (Finset.mem_image.mpr ⟨(i,a,b),Finset.mem_univ _,rfl⟩)
  choose C hC using hi
  refine ⟨P,C,hp,?_⟩
  funext i
  ext a b
  change polyMap n (C i a b) / polyMap n P = A i a b
  rw [hC,mul_div_cancel_left₀ _ (show polyMap n P ≠ 0 from IsFractionRing.to_map_eq_zero_iff.not.mpr hp)]

end Realize

end
end SharpPeriods.Descent
