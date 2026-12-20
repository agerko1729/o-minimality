module

public import PeriodGeometricLanguage.Canonical
public import PeriodGeometricIntegrals

@[expose] public section

/-!
# The same filtration works on the equivalent expansions
-/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.GeometricLanguage

open GeometricPeriods SharpLN.LN SharpLN.Filtration Converse
variable {S : Schemes.Space} [Smooth S.hom]

def Equivalent (L : Assignment) := ∀ n (X : Set (RealSpace n)), Def L X ↔ Def periods X

theorem affine : Equivalent PerversePeriods.constructed := by
  rw [Equivalent,perverse]
  exact PerversePeriods.equivalent

theorem global (d : ℤ) : Equivalent (GeometricGlobal.language d) := by
  rw [Equivalent,GeometricGlobal.eq_scalar,perverse]
  exact fun n X => (PerversePeriods.verified.language n X).2.symm

theorem scheme (J : ℕ → ℕ) : Equivalent (LocalPeriods.LocalClass.Generated J) :=
  fun n X => (GeometricIntegrals.verified.scheme 0 J n X).symm.trans (global 0 n X)

theorem projective (J : ℕ → ℕ) : Equivalent (Realized.Projective J) :=
  fun n X => (GeometricIntegrals.verified.projective 0 J n X).symm.trans (global 0 n X)

theorem integrals (L : Assignment) : Included periods L ↔ Integrals L := by
  rw [← GeometricIntegrals.verified.least 0 L]
  exact ⟨fun h n X e => h n X ((global 0 n X).mp e),fun h n X e => h n X ((global 0 n X).mpr e)⟩

theorem identical {L : Assignment} (h : Equivalent L) (B : Assignment) (G : ℕ → ℕ) :
    Common.Sharp L B G ↔ Common.Sharp periods B G := by
  have eq : Common.Restricted L = Common.Restricted periods := by
    funext n X F D
    exact propext (and_congr_left fun _ => h n X)
  exact ⟨fun a => ⟨eq ▸ a.structureTheorem,fun n X => (a.exhaustive n X).trans (h n X)⟩,
    fun a => ⟨eq.symm ▸ a.structureTheorem,fun n X => (a.exhaustive n X).trans (h n X).symm⟩⟩

theorem estimates : LocalPeriods.LocalClass.Conclusion periods := perverse.symm ▸ PerversePeriods.estimates

end SharpPeriods.GeometricLanguage
