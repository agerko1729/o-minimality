module

public import PeriodSchemes.Cost
public import PeriodSchemes.Local
public import PeriodSchemes.Identification

@[expose] public section

/-!
# Complex schemes and the transport of their period diagrams
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings

def GeometryClaims : Prop :=
  (∀ (R : Type) [CommRing R] [Algebra ℂ R],
    Nonempty (Character R ≃ₜ Point (affine R))) ∧
  (∀ (X Y : Space) (f : X ⟶ Y) [IsOpenImmersion f.left], Topology.IsOpenEmbedding (along f)) ∧
  (∀ (X Y : Space) (f : X ⟶ Y) [IsClosedImmersion f.left], Topology.IsClosedEmbedding (along f)) ∧
  (∀ (X T S : Space) (p : X ⟶ S) (u : T ⟶ S), Nonempty (Point (pull p u) ≃ₜ matching p u)) ∧
  (∀ (X Y S : Space) (p : X ⟶ S) (f : Y ⟶ X) (K : Type) [CommRing K] [Algebra ℂ K]
    (u : affine K ⟶ S) [Algebra.FiniteType ℂ K] [LocallyOfFiniteType p.left] [QuasiCompact p.left]
    [IsSeparated p.left] [IsClosedImmersion f.left], ∃ m, ∃ C : Cover (pull p u) m,
      ∃ T : Regions C (pullMap p u f), Nonempty (AffineRings.Layout (T.covering (pr₂ p u)).cochains))

theorem geometry_verified : GeometryClaims :=
  ⟨fun R _ _ => ⟨affineHomeo R⟩,fun _ _ f _ => along_embedding f,fun _ _ f _ => closed_embedding f,
    fun _ _ _ p u => ⟨pullHomeo p u⟩,fun _ _ _ p f _ _ _ u _ _ _ _ _ => local_diagram p f u⟩

def TransportClaims : Prop :=
  ∀ (X Y S T : Space) [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom]
    (p : X ⟶ S) (f : Y ⟶ X) (u : T ⟶ S) (k : ℕ) (s t : Point T) (γ : Path s t)
    (c : betti (pr₂ p u) (pullMap p u f) s k) (d : betti (pr₂ p u) (pullMap p u f) t k),
    Travels _ _ k γ c d ↔ Travels p f k (γ.map (continuous_along u))
      ((Cycles.Transport.singular k).map (Canonical.comparison p f u s).hom c)
      ((Cycles.Transport.singular k).map (Canonical.comparison p f u t).hom d)

theorem transport_verified : TransportClaims := by
  intro X Y S T _ _ p f u k s t γ c d
  rw [← Canonical.rebase_eq,← Canonical.rebase_eq]
  exact base_travels p f k u γ c d

def PeriodClaims : Prop :=
  (∀ (X Y : Space) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] (f : Y ⟶ X) [IsClosedImmersion f.left]
    (K : Type) [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (B : AffineRings.Affine K),
    ∃ m, ∃ C : Cover X m, ∃ E : Frame C, Nonempty ((E.data p B f).Space ≃ₜ Point X) ∧
      ∀ (k d : ℕ) (U : Set B.Ambient), Volumes.Signs U d →
        ∃ b, ∀ N ≥ b, (E.complex p B f).Bounded U k N 0) ∧
  (∀ j, j+581 ≤ 2^20 → Cycles.Conclusion (Cech.Given j) periodFormat)

theorem periods_verified : PeriodClaims := by
  refine ⟨?_,sharp_cech⟩
  intro X Y _ _ f _ K _ _ p B
  have _ := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨m,⟨C⟩⟩ := exists_cover X
  exact ⟨m,C,C.frame,⟨C.frame.homeo p B f⟩,fun k _ _ h => C.frame.bounded p B f k h⟩

def Claims := GeometryClaims ∧ TransportClaims ∧ PeriodClaims

theorem verified : Claims := ⟨geometry_verified,transport_verified,periods_verified⟩
end SharpPeriods.Schemes
