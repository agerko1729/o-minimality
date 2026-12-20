module

public import PeriodKashiwaraBetti.Logarithm

@[expose] public section

/-!
# Strictness of morphisms at the mixed limit
-/

noncomputable section

namespace SharpPeriods.KashiwaraBetti

open Function Set AlgebraicGeometry GeometricPeriods Deligne DeligneGeometry
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC MC Q Weights Filtration C2)
open MixedComparison (V)
open scoped Schemes Classical
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
  {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}



section
variable {U E : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]
  {L : Set U} {K : Set E} {Z : Mixed L} {Y : Mixed K}
  {A : Module.End ℂ U} {B : Module.End ℂ E} {J : Fin (l+1) → Submodule ℂ U} {H : Fin (l+1) → Submodule ℂ E}
  (a : AdmissibleWeights.Chain A J c) (b : AdmissibleWeights.Chain B H c)
  (m : RelativeMonodromy.Relative A J c Z.W) (n : RelativeMonodromy.Relative B H c Y.W)
  (f : U →ₗ[ℂ] E) (q : MapsTo f L (RationalHodge.fractions K))
  (t : ∀ v,B (f v)=f (A v)) (w : ∀ i,MapsTo f (J i) (H i)) (h : ∀ p,MapsTo f (Z.F p) (Y.F p))

include a b m n q t w h
theorem natural : Z.Maps Y f :=
  ⟨q,fun i => RelativeMonodromy.functorial m n f.toAddMonoidHom t w a.first a.last b.first a.centers i,h⟩

theorem strict (i p : ℤ) : (Z.F p ⊓ Z.W i).map f=Y.F p ⊓ Y.W i ⊓ f.range :=
  (natural a b m n f q t w h).joint i p
end


end SharpPeriods.KashiwaraBetti
