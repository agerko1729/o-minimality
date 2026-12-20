module

public import PeriodGeometricPeriods.Image

@[expose] public section

/-!
# Betti transport along a path equals algebraic parallel transport
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open AlgebraicBundle
open scoped Schemes

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

namespace Image
variable {x y : Schemes.Point S} (γ : Path x y)

theorem transports (w : ∀ t, P.cycles (γ t)) :
    Along D.F γ (fun i => D.dual (γ i) (w i)) ↔ P.space.constant P.degree γ w :=
  RelativeBetti.Local.transport P.p P.i P.degree P.stable D.F D.comparison γ w

theorem atTime (w : ∀ t, P.cycles (γ t)) (i) {z : Schemes.Point S} (hi : γ i = z) :
    HEq (D.dual (γ i) (w i)) (D.dual z (P.space.atTime P.degree γ w i hi)) := by
  subst z
  rfl

theorem travel {a : P.cycles x} {b : P.cycles y} (ht : P.Travels γ a b) :
    D.dual y b = parallel D.F (.mk γ) (D.dual x a) := by
  obtain ⟨w,⟨hw,ha,hb⟩,_⟩ := (RelativeBetti.Local.endpoint P.space P.degree γ P.stable a b).mp ht
  have h := (D.transports γ w).mpr ((RelativeBetti.Local.carries_iff P.space P.degree γ w P.stable).mp hw)
  have h₀ := D.atTime γ w 0 γ.source
  have h₁ := D.atTime γ w 1 γ.target
  rw [ha] at h₀
  rw [hb] at h₁
  exact eq_of_heq (h₁.symm.trans (along_monodromy D.F γ _ h h₀))

theorem travel_iff (a : P.cycles x) (b : P.cycles y) :
    P.Travels γ a b ↔ D.dual y b = parallel D.F (.mk γ) (D.dual x a) := by
  refine ⟨D.travel γ,fun he => ?_⟩
  let c := RelativeBetti.Local.lift P.space P.degree γ P.stable a 1 γ.target
  have hc : P.Travels γ a c := (RelativeBetti.Local.enters P.space P.degree γ P.stable a 1 γ.target).symm
  rwa [← (D.dual y).injective (he.trans (D.travel γ hc).symm)] at hc

end Image

end SharpPeriods.GeometricPeriods
