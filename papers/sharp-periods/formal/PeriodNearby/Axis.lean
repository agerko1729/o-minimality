module

public import PeriodNearby.Trait
public import PeriodNearby.Extension
public import PeriodGeometry.AxisEuler

@[expose] public section

/-!
# Subquotients and extensions on every transverse axis
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice AlgebraicChart

variable {n a r s t : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n) (hi : i.val < D.s)

theorem axis_leibniz (V : D.Actions r) : Leibniz (D.axisEuler i V hi) := fun c x =>
  ⟨D.axisDiff i (D.order.symm i) c,(D.axisOps i V).leibniz _ _ x⟩

theorem axis_iff (V : D.Actions r) : D.Tame i V hi ↔ Regular (D.axisEuler i V hi) := by
  constructor
  · rintro ⟨N,q,hN,hs,hq⟩
    exact ⟨N,q,hN,full_of_span N (D.uniformizer i) hs,hq⟩
  · rintro ⟨N,q,hN,hs,hq⟩
    exact ⟨N,q,hN,span_of_full N (D.uniformizer i).ne_zero hs,hq⟩

variable {D i hi} {X : D.Actions r} {Y : D.Actions s} {Z : D.Actions t}
  {u : Row D.Field r →ₗ[D.At i] Row D.Field s} {v : Row D.Field s →ₗ[D.At i] Row D.Field t}

theorem axis_sub (h : Morphism (D.axisEuler i X hi) (D.axisEuler i Y hi) u)
    (hu : Function.Injective u) (hy : D.Tame i Y hi) : D.Tame i X hi := by
  rw [axis_iff] at hy ⊢
  exact h.subobject hu (punctured (D.uniformizer i).ne_zero).2 (punctured (D.uniformizer i).ne_zero).1 hy

theorem axis_quotient (h : Morphism (D.axisEuler i X hi) (D.axisEuler i Y hi) u)
    (hu : Function.Surjective u) (hx : D.Tame i X hi) : D.Tame i Y hi := by
  rw [axis_iff] at hx ⊢
  exact h.quotient hu hx

theorem axis_extension (g : Morphism (D.axisEuler i X hi) (D.axisEuler i Y hi) u)
    (h : Morphism (D.axisEuler i Y hi) (D.axisEuler i Z hi) v) (he : u.range = v.ker)
    (hv : Function.Surjective v) (hx : D.Tame i X hi) (hz : D.Tame i Z hi) : D.Tame i Y hi := by
  rw [axis_iff] at hx hz ⊢
  exact extension h g (axis_leibniz _ _ _ Y) he hv (punctured (D.uniformizer i).ne_zero).1 hx hz

end SharpPeriods.Nearby
