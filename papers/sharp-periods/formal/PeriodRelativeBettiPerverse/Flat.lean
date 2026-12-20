module

public import PeriodRelativeBettiPerverse.Near
public import PeriodRelativeBettiLocalSystem

@[expose] public section

/-!
# Rational and complex Betti fields satisfy the finite local system condition
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter
open scoped Classical Topology

theorem iso_of_evaluation {K : Type} [Field K] {A B : Mod K} {C : Type} [AddCommGroup C] [Module K C]
    (f : A ⟶ B) (r : B →ₗ[K] C) (hr : Function.Bijective r) (e : A ≃ₗ[K] C)
    (h : ∀ x, r (f x) = e x) : IsIso f := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro x y he
    exact e.injective ((h x).symm.trans ((congrArg r he).trans (h y)))
  intro y
  obtain ⟨x,hx⟩ := e.surjective (r y)
  exact ⟨x,hr.1 ((h x).trans hx)⟩

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
    (hB : Local.Stable F) (hS : Contracts S) (hf : F.IntegralFinite k)

include hB hS hf

theorem rational_system : LocalSystem (LocalSystem.localSystem F k) := by
  intro x
  obtain ⟨c,_⟩ := LocalSystem.charts F hB hS x univ univ_mem
  let _ := c.finite k hf
  let M := ModuleCat.of ℚ (c.coeff k)
  let s : M ⟶ sect (LocalSystem.localSystem F k) c.U := ModuleCat.ofHom (LocalSystem.onOpen k F c.U)
  refine of_chart _ x (c.incl c.atCenter) s (fun y hy => ?_)
  refine iso_of_evaluation _ (LocalSystem.evaluate F k y)
    (LocalSystem.fiberIso F k hB hS y).bijective (LocalSystem.coordinate F k c.all y hy) (fun v => ?_)
  exact LocalSystem.read_germ F k hy (LocalSystem.onOpen k F c.U v)

theorem complex_system : LocalSystem (F.rule k).sheaf := by
  intro x
  obtain ⟨c,_⟩ := LocalSystem.charts F hB hS x univ univ_mem
  let _ := hf x
  obtain ⟨r,_,B,_⟩ := Scalar.basis (F.pair x) k
  let _ : FiniteDimensional ℂ (F.V k x) := Module.Finite.of_basis B
  let M := ModuleCat.of ℂ (c.coeffC k)
  let _ : FiniteDimensional ℂ M := (LocalSystem.coordinateC F k c.all x (c.incl c.atCenter)).symm.finiteDimensional
  let s : M ⟶ sect (F.rule k).sheaf c.U := ModuleCat.ofHom (F.restrictTo k c.U)
  refine of_chart _ x (c.incl c.atCenter) s (fun y hy => ?_)
  refine iso_of_evaluation _ ((F.rule k).evaluate y)
    ((Local.system F k hB hS.joins).bijective y) (LocalSystem.coordinateC F k c.all y hy) (fun v => ?_)
  exact ((F.rule k).value_germ hy _).trans (F.restrict_value k c.U hy v)

end SharpPeriods.RelativeBetti.Perverse
