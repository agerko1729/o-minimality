module

public import PeriodRelativeBetti.Coefficient
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# An integral basis modulo torsion complexifies to a basis of relative homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators


open CategoryTheory Set Module

namespace Universal

variable {M V : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup V] [Module ℂ V]

abbrev tor (M : Type) [AddCommGroup M] [Module ℤ M] := Submodule.torsion ℤ M

abbrev clean (M : Type) [AddCommGroup M] [Module ℤ M] := M ⧸ Submodule.torsion ℤ M

local instance : Module ℤ (clean M) := Submodule.Quotient.module _

variable (f : M →+ V)

theorem kills : tor M ≤ (asLinear f).ker := by
  intro x hx
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  have he : (a:ℤ) • f x = 0 := by
    exact ((asLinear f).map_smul (a:ℤ) x).symm.trans ((congrArg (asLinear f) ha).trans (map_zero _))
  rw [← Int.cast_smul_eq_zsmul ℂ] at he
  exact (smul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero a.property))

def induce : clean M →ₗ[ℤ] V := (tor M).liftQ (asLinear f) (kills f)

theorem induce_mk (x : M) : induce f ((tor M).mkQ x) = f x := rfl

/-- The universal property of complexification, stated with additive
maps to avoid a choice of the action of the integers. -/
structure Extends : Prop where
  lifts : ∀ (Y : ModuleCat.{0} ℂ) (g : M →+ Y), ∃ u : V →ₗ[ℂ] Y, ∀ x, u (f x) = g x
  unique : ∀ (Y : ModuleCat.{0} ℂ) (u v : V →ₗ[ℂ] Y), (∀ x, u (f x) = v (f x)) → u = v

variable {f} (h : Extends f)

include h

omit [Module ℤ M] in
theorem spanning : Submodule.span ℂ (range f) = ⊤ := by
  let U := Submodule.span ℂ (range f)
  have hk : U.mkQ = 0 := h.unique (ModuleCat.of ℂ (V ⧸ U)) _ _ (fun x =>
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span (mem_range_self x)))
  exact top_unique fun x _ => (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun hk x)

theorem basis {r : ℕ} (b : Basis (Fin r) ℤ (clean M)) :
    ∃ B : Basis (Fin r) ℂ V, ∀ i, B i = induce f (b i) := by
  let v := fun i => induce f (b i)
  have hs : ⊤ ≤ Submodule.span ℂ (range v) := by
    rw [← spanning h,Submodule.span_le]
    rintro _ ⟨x,rfl⟩
    rw [← induce_mk f x,← b.sum_repr ((tor M).mkQ x),map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [(induce f).map_smul,← Int.cast_smul_eq_zsmul ℂ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  let e := Pi.basisFun ℂ (Fin r)
  let a : clean M →ₗ[ℤ] (Fin r → ℂ) := b.constr ℤ e
  obtain ⟨g,hg⟩ := h.lifts (ModuleCat.of ℂ (Fin r → ℂ)) (a.comp (tor M).mkQ).toAddMonoidHom
  have he (x : clean M) : g (induce f x) = a x := by
    obtain ⟨x,rfl⟩ := (tor M).mkQ_surjective x
    exact hg x
  have hi : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp g
    rw [show g ∘ v = e by funext i;exact (he (b i)).trans (b.constr_basis ..)]
    exact e.linearIndependent
  exact ⟨Basis.mk hi hs,fun i => Basis.mk_apply _ _ i⟩

theorem finite [Module.Finite ℤ M] : FiniteDimensional ℂ V := by
  obtain ⟨B,_⟩ := basis h (finBasis ℤ (clean M))
  exact Module.Finite.of_basis B

theorem kernel [Module.Finite ℤ M] (x : M) : f x = 0 ↔ x ∈ tor M := by
  refine ⟨fun hx => ?_,fun hx => kills f hx⟩
  let y : clean M := (tor M).mkQ x
  let b := finBasis ℤ (clean M)
  obtain ⟨B,hB⟩ := basis h b
  have he : ∑ i, ((b.repr y i : ℤ) : ℂ) • B i = 0 := by
    simp only [hB,Int.cast_smul_eq_zsmul,← (induce f).map_smul,← map_sum,b.sum_repr]
    exact hx
  have hv := Fintype.linearIndependent_iff.mp B.linearIndependent _ he
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change y = 0
  apply b.repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply]
  exact Int.cast_eq_zero.mp (hv i)

omit h in
/-- Complex cohomology classes with integral values on all
integral cycles. -/
def integralDual (f : M →+ V) : Set (Dual ℂ V) := {a | ∀ x, ∃ z : ℤ, (z:ℂ) = a (f x)}

theorem integral_basis [Module.Finite ℤ M] :
    ∃ (r : ℕ) (B : Basis (Fin r) ℂ V), ∀ a : Dual ℂ V,
      a ∈ integralDual f ↔ ∀ i, ∃ z : ℤ, (z:ℂ) = a (B i) := by
  let b := finBasis ℤ (clean M)
  obtain ⟨B,hB⟩ := basis h b
  refine ⟨_,B,fun a => ⟨fun ha i => ?_,fun ha x => ?_⟩⟩
  · obtain ⟨v,hv⟩ := (tor M).mkQ_surjective (b i)
    rw [hB,← hv,induce_mk]
    exact ha v
  · choose z hz using ha
    let y : clean M := (tor M).mkQ x
    refine ⟨∑ i, b.repr y i * z i,?_⟩
    rw [← induce_mk f x]
    change _ = a (induce f y)
    conv_rhs => rw [← b.sum_repr y,map_sum,map_sum]
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul,hz,hB,(induce f).map_smul,← Int.cast_smul_eq_zsmul ℂ,map_smul,smul_eq_mul]

end Universal

theorem universal (P : TopPair.{0}) (n : ℕ) : Universal.Extends (inc P n) :=
  ⟨exists_lift P n,fun Y _ _ h => ext P n Y h⟩

end SharpPeriods.RelativeBetti
