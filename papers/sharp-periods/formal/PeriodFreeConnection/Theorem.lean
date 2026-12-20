module

public import PeriodFreeConnection.Arithmetic
public import PeriodFreeConnection.Compare

@[expose] public section

/-!
# Affine flat modules, horizontal germs, and generic arithmetic
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.FreeConnection

open CategoryTheory AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry Schemes

variable {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
  (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))


open HodgeSheaf HodgeComparison

variable {W : Schemes.Point (space A) → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  (E : ∀ x, W x ≃ₗ[ℂ] (Fin r → ℂ))
  (G : Rule (X := Points (space A)) (fun x => Module.Dual ℂ (W x)))

structure Claims : Prop where
  equation : ∀ {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
    (U : Op (space A)) (δ : Derivation ℂ (Op.ring U) (Op.ring U)) (w : Fin r → A),
    ((model D F).affine U).apply δ (lift U w) =
      ∑ i, δ (fromRing U (D.x i)) • lift U (F.apply (D.component i) w)
  horizontal : ∀ {A : Type} [CommRing A] [Algebra ℂ A] {n r : ℕ}
    (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
    (O : Set (Schemes.Point (space A))) (z : Row A r),
      Solves D F O z → AlgebraicBundle.Horizontal (model D F) O (dual z)
  comparison : ∀ {A : Type} [CommRing A] [Algebra ℂ A] [Smooth (space A).hom] {n r : ℕ}
    (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A))
    (W : Schemes.Point (space A) → Type) [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    (E : ∀ x, W x ≃ₗ[ℂ] (Fin r → ℂ))
    (G : Rule (X := Points (space A)) (fun x => Module.Dual ℂ (W x))),
      HorizontalRows D F E G → G.System →
        ∃ t : Comparison G.atPoint (model D F), t.toDR = primal E
  arithmetic : ∀ {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Smooth (space A).hom]
    {n r : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A (Fin r → A)),
    Arithmetic D F → WeylKatz.Bundle.Global (model D F)

theorem verified : Claims where
  equation := formula
  horizontal := fun _ _ _ _ h => h.horizontal
  comparison := fun _ _ _ _ _ _ _ h k => ⟨h.comparison k,rfl⟩
  arithmetic := fun _ _ h => h.global

end SharpPeriods.FreeConnection
