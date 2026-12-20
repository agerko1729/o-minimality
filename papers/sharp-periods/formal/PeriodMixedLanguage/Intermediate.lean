module

public import PeriodMixedLanguage.Absolute

@[expose] public section

/-!
# Sharpness is unchanged by adjoining any individual regular geometric periods
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedLanguage

open AlgebraicBundle GeometricPeriods GeometricScalar PerversePeriods SharpLN.LN SharpLN.Filtration Converse
open LocalPeriods.LocalClass (Section values)
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {j : ℕ}

abbrev Generators := ∀ n,Set (RealSpace n) → Prop

/-- Keep the intrinsic smooth absolute periods. The predicate selects
individual additional scalar graphs on arbitrary geometric strata. -/
def expansion (R : Generators) : Assignment := fun n X F d =>
  F = n ∧ d = 1 ∧ (Absolute n X ∨ R n X)

def Regular (R : Generators) := ∀ n X,R n X → GeometricScalar.Graph PerversePeriods.all n X

theorem intermediate {R : Generators} (h : Regular R) : GeometricProducts.Conclusion (expansion R) := by
  have lower : Included GeometricProducts.periods (expansion R) := by
    have u : Included (expansion R) (expansion R) := fun _ _ e => e
    exact of_atoms fun _ _ _ _ v => u.atom ⟨rfl,rfl,.inl (absolute.mpr v.2.2)⟩
  have upper : Included (expansion R) GeometricLanguage.periods := by
    apply of_atoms
    intro n X F d z
    rcases z.2.2 with v | v
    · have u : Included GeometricProducts.periods GeometricLanguage.periods :=
        fun _ _ => (GeometricProducts.verified.smooth.same _ _).mp
      exact u.atom ⟨rfl,rfl,absolute.mp v⟩
    · rw [GeometricLanguage.perverse]
      have u : Included PerversePeriods.periods PerversePeriods.periods := fun _ _ e => e
      exact u.atom ⟨rfl,rfl,h _ _ v⟩
  have e : GeometricLanguage.Equivalent (expansion R) := fun n X =>
    ⟨upper n X,fun z => lower n X ((GeometricProducts.verified.smooth.same n X).mpr z)⟩
  have r := GeometricLanguage.verified.global 0
  rw [GeometricGlobal.eq_scalar] at r
  have s : Common.Scope (expansion R) := GeometricScalar.scope.of_equivalent
    (fun n X v => (e n X).mpr ((r n X).mp v)) (fun n X v => (r n X).mpr ((e n X).mp v))
  exact ⟨e,GeometricLanguage.verified.filtration e,LocalPeriods.LocalClass.conclusion s⟩

end SharpPeriods.MixedLanguage
