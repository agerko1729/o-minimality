module

public import PeriodPureCech.Relative
public import PeriodPureSubcover.Schemes

@[expose] public section

/-! # Change of Čech cover on the intrinsic completed classes -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureCech
open AlgebraicBundleCech PureForms Schemes CoverIndependence
variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m} {b : Y ⟶ X}
  (T : Regions C b) (V : Regions D b) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K)

/-- The form filtration on the intrinsic Hartshorne classes, by
restriction to actual intersection rings. -/
def intrinsic (k : ℕ) (j : ℤ) : Submodule K (T.Cohomology p k) :=
  (PureSubcover.flag (T.covering p) k j).comap ((Embeddings.generators (T.covering p)).π.induced k)

theorem reads {k j} (z : T.Cohomology p k) :
    underlying T p z ∈ F (diagram T p) k j ↔ z ∈ intrinsic T p k j :=
  step (T.covering p) (plain T p) j (T.restricted p z)

theorem projects {a : Fin m → Fin l} (h : Retains a C D) (ha : Function.Injective a)
    (k) (z : T.Cohomology p k) :
    V.restricted p (h.equiv T V p ha k z) = PureSubcover.restrict T V p h ha k (T.restricted p z) :=
  Refinement.intrinsic_projects a (h.refines.hom T V p) z

variable (Z : Regions (both C D) b)

theorem commutes {k} (z : T.Cohomology p k) :
    V.restricted p (compareVia T V Z p k z) = PureSubcover.compare T V p Z k (T.restricted p z) := by
  obtain ⟨w,rfl⟩ := ((first C D).equiv Z T p (Fin.castAdd_injective _ _) k).surjective z
  rw [compareVia,PureSubcover.compare,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,projects,projects,LinearEquiv.symm_apply_apply]

theorem preserves {k} (j) (z : T.Cohomology p k) :
    compareVia T V Z p k z ∈ intrinsic V p k j ↔ z ∈ intrinsic T p k j := by
  change V.restricted p _ ∈ PureSubcover.flag _ k j ↔ T.restricted p z ∈ PureSubcover.flag _ k j
  rw [commutes,PureSubcover.comparison]

include Z in
theorem strict_iff : (filtration (diagram T p)).Strict ↔ (filtration (diagram V p)).Strict :=
  (strictness (T.covering p) (plain T p)).trans
    ((PureSubcover.strictness T V p Z).trans (strictness (V.covering p) (plain V p)).symm)

variable [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion b.left]

theorem cover_independent {k} (j) (z : T.Cohomology p k) :
    compare T V p k z ∈ intrinsic V p k j ↔ z ∈ intrinsic T p k j :=
  preserves T V p _ j z

theorem refines {a : Fin m → Fin l} (h : Refines a C D) {k} (j) (z : T.Cohomology p k) :
    h.act T V p k z ∈ intrinsic V p k j ↔ z ∈ intrinsic T p k j := by
  rw [h.canonical]
  exact cover_independent T V p j z

end SharpPeriods.PureCech
