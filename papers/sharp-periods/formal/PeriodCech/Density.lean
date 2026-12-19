module

public import PeriodCech.Differential
public import PeriodCech.Compatible

@[expose] public section

/-!
# Pullback of periods plus a total differential
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN MeasureTheory Filter

namespace Refinement

variable {X : Type} [TopologicalSpace X] {a b m l k n N : ℕ}
  {U : Cover X m} {V : Cover X l} {A : Set X}
  {D : Diagram.Bundle (shape m) (RealSpace a)} {E : Diagram.Bundle (shape l) (RealSpace b)}
  {t : RealSpace a} {s : RealSpace b}
  (F : Refinement U V) (P : U.Atlas A (D.fiber t)) (Q : V.Atlas A (E.fiber s))
  (C : Diagram.Coordinates D) (M : Diagram.Coordinates E)

namespace Compatible

variable {F P Q C M} {ω θ : Diagram.Forms C} {η : Diagram.Forms M}
  {W : Set (RealSpace a)} (h : F.Compatible P Q k ω η θ) (hC : C.Maps W N) (ht : t ∈ W)

variable {j : Index m} (hn : n+level j = k)
  {σ : Simp ((D.fiber t).X j) n} (hσ : σ ∈ tame (C.place t j) n)

include h hC ht hn hσ in
theorem evaluate_atom :
    (ω.cochain t n j - F.pullback P Q (η.cochain s) n j) (atom σ) = (θ.cochain t).check n j (atom σ) := by
  let μ := volume.restrict (simplex n)
  let Y := density ((C.place t j) ∘ sample σ) (ω.field t n j)
  let L := density ((M.place s (F.target j)) ∘ F.link P Q j ∘ sample σ) (η.field s n (F.target j))
  let Z := fun x => F.weight j * L x
  have hY : Integrable Y μ := Cohomologous.density_integrable hn hσ h.first
  have hZ : Integrable Z μ := by
    by_cases hw : F.weight j = 0
    · simp [Z,hw]
    have he : level (F.target j) = level j := (Change.entry_support F.chart hw).2
    have hl : n+level (F.target j) = k := he.symm ▸ hn
    have hh := Cohomologous.density_integrable hl (h.maps.tame hσ) h.second
    exact hh.const_mul _
  have hi : ∀ᵐ x ∂μ, ∀ i e, ContDiffAt ℝ ⊤ ((C.place t i) ∘ (D.map i j e t) ∘ sample σ) x :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr fun e => Cohomologous.analytic _ (hC.tame ht e hσ)
  have heq : ∀ᵐ x ∂μ, (Y-Z) x = θ.pull t n j (sample σ) x := by
    filter_upwards [Cohomologous.analytic _ hσ,hi,Cohomologous.analytic _ (h.maps.tame hσ)] with x hx he hy
    exact h.identity _ _ hn _ _ hx he hy
  rw [Cohomologous.check_integral hC ht hn hσ h.primitive (hY.sub hZ) heq,LinearMap.sub_apply]
  simp only [pullback,LinearMap.smul_apply,LinearMap.comp_apply,mapping_atom,Diagram.Forms.cochain,extend_atom,
    smul_eq_mul,Pi.sub_apply]
  change (∫ x, Y x ∂μ) - F.weight j * (∫ x, L x ∂μ) = ∫ x, Y x-Z x ∂μ
  rw [integral_sub hY hZ]
  exact congrArg (fun u => (∫ x, Y x ∂μ) - u) (integral_const_mul _ _).symm

end Compatible

end Refinement
end SharpPeriods.Cech
