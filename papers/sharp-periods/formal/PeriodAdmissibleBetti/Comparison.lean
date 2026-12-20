module

public import PeriodAdmissibleBetti.Weight

@[expose] public section

/-!
# The complex steps are scalar extensions of the rational steps
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

variable {P s} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
open AdmissibleScalars (Expansion)

namespace Weights

variable (h : Weights W c)
include h

theorem scalar_space (i : Fin (l+1)) :
    W s i=AdmissibleScalars.extend (L:=ℂ) (scalar P s).toAddMonoidHom (rational W s i) := by
  apply le_antisymm
  · have e : Submodule.span ℂ (RationalHodge.within (Set.range (scalar P s)) (W s i))=⊤ := by
      rw [fractions]
      exact h.defined _ _
    have t : ⊤ ≤ (AdmissibleScalars.extend (L:=ℂ) (scalar P s).toAddMonoidHom (rational W s i)).comap (W s i).subtype := by
      rw [← e]
      apply Submodule.span_le.mpr
      rintro ⟨v,hv⟩ ⟨x,rfl⟩
      exact Submodule.subset_span ⟨x,hv,rfl⟩
    exact fun v hv => t (x:=⟨v,hv⟩) Submodule.mem_top
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  exact hv

theorem expansion (γ : Path s s) :
    Expansion (moveQ P γ).toLinearMap (forms P γ).toLinearMap (rational W s) (W s)
      (scalar P s).toAddMonoidHom := by
  obtain ⟨_,b,d,a⟩ := bases P s
  exact AdmissibleScalars.expansion b d (scalar P s) a (fun v => (Monodromy.move_value P γ v).symm)
    (h.scalar_space (s:=s))

end Weights


end SharpPeriods.AdmissibleBetti
