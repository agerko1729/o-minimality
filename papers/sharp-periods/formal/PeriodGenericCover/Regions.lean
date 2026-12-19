module

public import PeriodReducible.Members
public import PeriodSchemes.Chart

@[expose] public section

/-!
# Affine intersections of an embedded pair over a field
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] (f : X ⟶ Spec (.of K)) (V : Member X)
  (i : Fin 2) (U : Set X) (R : Type) [CommRing R] [Algebra K R]

/-- The embedding of an affine chart is determined by the member of
the pair and the ambient open set. -/
structure Region where
  inc : Spec (.of R) ⟶ V.Y i
  openImmersion : IsOpenImmersion inc
  support : Set.range inc = V.f i ⁻¹' U
  overBase : inc ≫ V.f i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K R))

attribute [instance] Region.openImmersion

variable {f V i U R}

namespace Region

variable (A : Region f V i U R)

def into : Spec (.of R) ⟶ X := A.inc ≫ V.f i

instance : Mono A.into := by unfold into;infer_instance

theorem base : A.into ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  rw [into,Category.assoc,A.overBase]

theorem inside : Set.range A.into ⊆ U := by
  rintro _ ⟨x,rfl⟩
  exact A.support.subset (mem_range_self x)

theorem lift {Z : Scheme} (v : Z ⟶ V.Y i) (h : Set.range (v ≫ V.f i) ⊆ U) :
    ∃ g, g ≫ A.into = v ≫ V.f i := by
  have e : Set.range v ⊆ Set.range A.inc := by
    rw [A.support]
    rintro _ ⟨x,rfl⟩
    exact h (mem_range_self x)
  exact ⟨IsOpenImmersion.lift A.inc v e,by rw [into,← Category.assoc,IsOpenImmersion.lift_fac]⟩

include A in
theorem finite [LocallyOfFiniteType f] : Algebra.FiniteType K R := by
  have h : LocallyOfFiniteType (A.inc ≫ V.f i ≫ f) := inferInstance
  rw [A.overBase] at h
  apply RingHom.finiteType_algebraMap.mp
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)
    (φ := CommRingCat.ofHom (algebraMap K R))).mp h

variable {j : Fin 2} {W : Set X} {S : Type} [CommRing S] [Algebra K S]
  (B : Region f V j W S)

theorem factor (hi : i ≤ j) (hu : W ⊆ U) : ∃ g, g ≫ A.into = B.into := by
  obtain ⟨w,hw⟩ := V.arrows hi
  have he : (B.inc ≫ w) ≫ V.f i = B.into := by rw [Category.assoc,hw];rfl
  rw [← he]
  apply A.lift
  rw [he]
  exact B.inside.trans hu

end Region

end SharpPeriods.GenericCover
