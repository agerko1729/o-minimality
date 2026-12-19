module

public import PeriodNearby.Inverse
public import PeriodNearby.Bounded

@[expose] public section

/-!
# Descent of rational exponents over punctured discrete valuation rings
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Submodule Function

namespace Ramified

variable {R K S L N : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [Field L] [Algebra S L]
  [IsFractionRing S L] [IsDiscreteValuationRing S] [Algebra R S] [Algebra R L] [IsScalarTower R S L]
  [AddCommGroup N] [Module S N] [Module R N] [IsScalarTower R S N]
  {r e : ℕ} {E : EulerOp R (Row K r)} {D : EulerOp S N}
  {f : Row K r →ₗ[R] N} (h : Ramified E D f e)
  (g : K →ₐ[R] L) (v : N →ₗ[S] Row L r)
  (hv : ∀ x i, v (f x) i = g (x i))
  (ht : Irreducible E.t) (hw : Irreducible D.t)

include h hv ht hw

/-- A left inverse after extending scalars suffices for finiteness.
The extension itself may be infinite, for example a completion. -/
theorem valued (hn : Injective (fun y : N => E.t • y)) (hd : Regular D) : Regular E := by
  obtain ⟨u,hu⟩ := h.parameter
  refine h.descend (punctured ht.ne_zero).2 hn (fun P hp => ?_) hd
  refine bounded g ht hw h.positive hu (hp.map v) ?_
  exact fun x hx => ⟨f x,hx,funext (hv x)⟩

end Ramified

variable {R K S L : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [Field L] [Algebra S L]
  [IsFractionRing S L] [IsDiscreteValuationRing S] [Algebra R S] [Algebra R L] [IsScalarTower R S L]
  {r s e : ℕ} {E : EulerOp R (Row K r)} {D : EulerOp S (Row L s)} {f : Row K r →ₗ[R] Row L s}

theorem valued_rows (h : Ramified E D f e)
    (g : K →ₐ[R] L) (v : Row L s →ₗ[L] Row L r) (hv : ∀ x i, v (f x) i = g (x i))
    (ht : Irreducible E.t) (hw : Irreducible D.t) (hd : Regular D) : Regular E := by
  obtain ⟨u,hu⟩ := h.parameter
  have hn : algebraMap R S E.t ≠ 0 := by
    rw [hu]; exact mul_ne_zero u.ne_zero (pow_ne_zero _ hw.ne_zero)
  refine h.valued g (v.restrictScalars S) hv ht hw ?_ hd
  intro x y he
  apply (punctured (K := L) hn).1
  change algebraMap R S E.t • x = algebraMap R S E.t • y
  simpa only [IsScalarTower.algebraMap_smul] using he

end SharpPeriods.Nearby
