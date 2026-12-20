module

public import PeriodMixedStalks.Local
public import PeriodMixedStrictness

@[expose] public section

/-!
# Detecting reduction modulo the maximal ideal by evaluation in the complex fiber
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open IsLocalRing AlgebraicBundle HodgeComparison HodgeBundles
open scoped Pointwise

section Ring
variable {R V : Type} [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V]
  (q : R →+* ℂ) (h : RingHom.ker q = maximalIdeal R)

include h

theorem kills (f : V →ₛₗ[q] ℂ) : radical R V ≤ f.ker := by
  apply Submodule.smul_le.mpr
  intro a ha v _
  change f (a • v) = 0
  rw [map_smulₛₗ,show q a = 0 from h.ge ha,zero_smul]

theorem detects [Module.Finite R V] [Module.Free R V] (v : V)
    (hv : ∀ f : V →ₛₗ[q] ℂ, f v = 0) : v ∈ radical R V := by
  let B := Module.Free.chooseBasis R V
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex R V)
  rw [← B.sum_repr v]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem_smul _ Submodule.mem_top
  rw [← h]
  exact hv (q.toSemilinearMap.comp (B.coord i))

end Ring

variable {S : Schemes.Space} (M : S.left.Modules) (s : S.left)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

scoped instance finite : Module.Finite (Stalk.ring s) (Stalk.space M s) := by
  obtain ⟨U,h,⟨B⟩⟩ := Frame.local_basis M s
  exact Module.Finite.of_basis (Stalk.basis B s h)

scoped instance free : Module.Free (Stalk.ring s) (Stalk.space M s) := by
  obtain ⟨U,h,⟨B⟩⟩ := Frame.local_basis M s
  exact Module.Free.of_basis (Stalk.basis B s h)

variable (x : Schemes.Point S)

theorem kernel : RingHom.ker (Stalk.char x) = maximalIdeal (Stalk.ring (Schemes.origin x)) := by
  apply eq_maximalIdeal
  apply RingHom.ker_isMaximal_of_surjective
  obtain ⟨U,h,_⟩ := Op.neighborhood ⊤ (Schemes.origin x) trivial
  intro c
  refine ⟨Stalk.scalar _ h (algebraMap ℂ (Op.ring U) c),?_⟩
  rw [Stalk.char_germ x U h,Op.value_eq U _ h,AlgHom.commutes,Algebra.algebraMap_self_apply]

end SharpPeriods.MixedStalks
