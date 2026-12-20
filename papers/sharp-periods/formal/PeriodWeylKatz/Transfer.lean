module

public import PeriodWeylKatz.Model
public import PeriodWeylKatz.Frobenius

@[expose] public section

/-!
# From homogeneous central relations to the generic p-curvature
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylKatz

open SharpPeriods.Lattice Descent Horizontal.Principal Arithmetic SpecializationCenter AlgebraicBundleGrowth

variable {L M : Type} [Field L] [AddCommGroup M] [Module L M] {n r : ℕ}
  {D : Calculus L (Fin n)} (B : Connection D M) (E : Descent.Basis L M r)
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (P : Weyl K n V)
  (ρ : K →+* L) (u : Fin n → L)

namespace Map

variable {B P ρ u} (f : Map B P ρ u)

theorem coord_pow (i : Fin n) (p : ℕ) (v : V) :
    f.hom ((P.x i ^ p) v) = u i ^ p • f.hom v := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ',Module.End.mul_apply,f.coord,ih,smul_smul,pow_succ']

theorem deriv_pow (i : Fin n) (p : ℕ) (v : V) :
    f.hom ((P.d i ^ p) v) = (B.op i)^[p] (f.hom v) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [pow_succ',Module.End.mul_apply,f.deriv,ih,iterate_succ_apply']

theorem polynomial (s : Expr K (Fin n)) (p : ℕ) (v : V) :
    f.hom (s.op P.x p v) = value ρ u p s • f.hom v := by
  induction s generalizing v with
  | X i => exact f.coord_pow i p v
  | C a => simp [Expr.op,value,f.scalar]
  | add s t hs ht =>
    rw [Expr.op,LinearMap.add_apply,map_add,hs,ht,value,add_smul]
  | mul s t hs ht =>
    rw [Expr.op,Module.End.mul_apply,hs,ht,value,mul_smul]

/-- Multiplication by the polynomial can be cancelled in a
finitely generated ring once its value is nonzero generically. -/
theorem kills (s : Expr K (Fin n)) (g : Expr K (Symbol n)) (i : Fin n) (k : ℕ → ℕ)
    (hs : MvPolynomial.eval₂Hom ρ u s.poly ≠ 0)
    (he : ∀ p : ℕ, p.Prime → g.op P.action p = s.op P.x p * P.d i ^ (p*k p))
    (h : Vanishes P g) (v : V) : Kills B E i k (f.hom v) := by
  have hn : value ρ u 1 s ≠ 0 := by rwa [value_one]
  filter_upwards [f.divided E h v,frobenius ρ u s,large_mem (value ρ u 1 s)⁻¹,
    large_integral E (f.hom v)] with T hT hf ha hv hc
  filter_upwards [hT hc] with p hT hp
  have hx := hT hp
  rw [he p hp, Module.End.mul_apply, f.polynomial, f.deriv_pow] at hx
  exact (hf p hp).cancel E hn ha (hv.iterate hc i _) hx

end Map

/-- Algebraic independence of the position functions is automatic
on the generic extension of a coordinate chart. -/
theorem eval_injective [Algebra (FunctionField n) L] :
    Injective (MvPolynomial.eval₂Hom
      ((algebraMap (FunctionField n) L).comp coefficients)
      (fun i : Fin n => algebraMap (FunctionField n) L (Nil.pos i))) := by
  let f := (algebraMap (FunctionField n) L).comp (algebraMap (Boxes.CPoly n) (FunctionField n))
  have he : MvPolynomial.eval₂Hom ((algebraMap (FunctionField n) L).comp coefficients)
      (fun i => algebraMap (FunctionField n) L (Nil.pos i)) = f := by
    ext <;> simp [coefficients,Nil.pos,f]
  rw [he]
  exact (algebraMap (FunctionField n) L).injective.comp (IsFractionRing.injective _ _)

end SharpPeriods.WeylKatz
