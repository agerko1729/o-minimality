module

public import PeriodSpecializationGraph.Graph

@[expose] public section

/-!
# Rational V-filtrations on the graph of every polynomial
-/

namespace SharpPeriods.SpecializationGraph

open Set Function AlgebraicBundleGrowth AlgebraicBundleShear AlgebraicBundleNode WeylExtension SpecializationCanonical

set_option autoImplicit false

noncomputable section

/-!
## Functoriality of the graph differential module
-/

section vMap

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M}
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K n N}
  {f : M →ₗ[K] N} (hf : AlgebraicBundlePush.Linear P Q f)

def graphMap (f : M →ₗ[K] N) : Coeff M →ₗ[K] Coeff N := Finsupp.mapRange.linearMap f

@[simp] theorem single (k : ℕ) (u : M) : graphMap f (Finsupp.single k u) = Finsupp.single k (f u) :=
  Finsupp.mapRange_single (hf := f.map_zero)

include hf
theorem map_position (p : MvPolynomial (Fin n) K) (u : M) : position Q p (f u) = f (position P p u) := by
  induction p using MvPolynomial.induction_on generalizing u with
  | C a => simp [← MvPolynomial.algebraMap_eq,Algebra.algebraMap_eq_smul_one]
  | add a b ih ih' => simp only [map_add,LinearMap.add_apply,ih,ih']
  | mul_X p i ih =>
    have hh := hf (.inl i) u
    rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,
      show position Q (MvPolynomial.X i) = _ from evaluate_X _ i,
      show position P (MvPolynomial.X i) = _ from evaluate_X _ i,hh,ih]

variable (p : MvPolynomial (Fin n) K)
theorem linear : AlgebraicBundlePush.Linear (direct P p) (direct Q p) (graphMap f) := by
  intro i v
  suffices he : ((direct Q p).action i).comp (graphMap f) =
      (graphMap f).comp ((direct P p).action i) from DFunLike.congr_fun he v
  refine Finsupp.lhom_ext (fun j u => ?_)
  have hx (k : Fin n) : Q.x k (f u) = f (P.x k u) := hf (.inl k) u
  have hd (k : Fin n) : Q.d k (f u) = f (P.d k u) := hf (.inr k) u
  rcases SpecializationPush.covers i with rfl | rfl | ⟨k | k,rfl⟩
  all_goals simp only [Weyl.action,SpecializationPush.move,Sum.map_inl,Sum.map_inr,Sum.elim_inl,
    Sum.elim_inr,target,normal,coordinate,derivative,LinearMap.comp_apply,LinearMap.sub_apply,
    Module.End.mul_apply,single,lift_single,up_single,down_single,map_sub,map_smul,hx,hd,map_position hf]

end vMap

/-!
## Rational V-filtrations on the graph of every polynomial
-/

section vClaims

structure Claims : Prop where
  canonical : SpecializationCanonical.Claims
  extension : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (P : Weyl K n M) (b : Bool), Regular P → Regular (extend P b)
  graph : ∀ {K M : Type} [Field K] [CharZero K] [IsAlgClosed K] [Uncountable K]
    [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M) (p : MvPolynomial (Fin n) K),
    Regular P → Regular (direct P p) ∧ Nonempty (KM (direct P p))
  action : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    (P : Weyl K n M) (p : MvPolynomial (Fin n) K),
    (direct P p).x 0 = lift (position P p) - down K M ∧ (direct P p).d 0 = up K M ∧
    ∀ i : Fin n,(direct P p).x i.succ = lift (P.x i) ∧
      (direct P p).d i.succ = lift (P.d i) - up K M * lift (position P (MvPolynomial.pderiv i p))
  strict : ∀ {K M N : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {n : ℕ} {P : Weyl K n M} {Q : Weyl K n N}
    (f : M →ₗ[K] N) (p : MvPolynomial (Fin n) K) (A : KM (direct P p)) (B : KM (direct Q p)),
    AlgebraicBundlePush.Linear P Q f → ∀ a, (A.V a).map (graphMap f) = (graphMap f).range ⊓ B.V a

theorem verified : Claims where
  canonical := SpecializationCanonical.verified
  extension := @extension
  graph P p h := ⟨regular P p h,canonical P p h⟩
  action P p := ⟨target P p,normal P p,fun i => ⟨coordinate P p i,derivative P p i⟩⟩
  strict _ p A B h a := A.strict B (linear h p) a

end vClaims

end
end SharpPeriods.SpecializationGraph
