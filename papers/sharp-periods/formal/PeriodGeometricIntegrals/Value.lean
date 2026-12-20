module

public import PeriodGeometricIntegrals.Pairing

@[expose] public section

/-!
# One finite presentation computes the same periods in all fibers
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

variable [Nontrivial K] [Algebra.Smooth ℂ K] [∀ i,Algebra.Smooth K (B.R i)]
  (T : AlgebraicBundleCut.Ready B k) (v : B.H k)

theorem value (w : B.rel.Z) (h : B.rel.cls w = v.val) (x : Pt K)
    (b : GeometricDiagram.cycles B k x) :
    (presentation B S E k w).pairing.value (S.store x) (mark B S E k x b) = T.value x v b := by
  let C := T.atPoint x
  have e := computes B S E k C.map C.presentation v w h (C.order.symm b)
  have a : C.map.place.betti k (C.order.symm b) = b := C.order.apply_symm_apply b
  rw [a] at e
  exact e

def realizes (P : Hartshorne.Presentation S.dim) : Prop :=
  ∃ t : ∀ x, GeometricDiagram.cycles B k x → (P.bundle.fiber (S.store x)).H P.degree,
    (∀ x, S.store x ∈ P.used) ∧
    (∀ x b, P.pairing.value (S.store x) (t x b) = T.value x v b) ∧
    ∀ {x y} (γ : Path x y) b c, GeometricDiagram.Travel B k γ b c →
      P.bundle.Travels (γ.map S.continuous_store) P.degree (t x b) (t y c)

theorem exists_diagram (H : Nonempty B.Presentation) :
    ∃ (P : Hartshorne.Presentation S.dim) (d : ℕ), (∀ N, d ≤ N → P.Bounded N) ∧ realizes B S k T v P := by
  obtain ⟨E⟩ := H
  obtain ⟨w,h⟩ := B.rel.onto v.val
  obtain ⟨d,hd⟩ := bounded B S E k w
  exact ⟨presentation B S E k w,d,hd,mark B S E k,fun _ => mem_univ _,value B S E k T v w h,
    fun γ _ _ hγ => travels B S E k γ hγ⟩

end SharpPeriods.GeometricIntegrals
