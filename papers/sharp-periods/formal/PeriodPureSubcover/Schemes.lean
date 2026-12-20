module

public import PeriodCoverIndependence
public import PeriodPureSubcover.Filters

@[expose] public section

/-! # Comparison on two affine covers of an algebraic scheme pair -/

noncomputable section

open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureSubcover
open Schemes CoverIndependence
variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m}
    {a : Fin m → Fin l} {b : Y ⟶ X} (T : Regions C b) (V : Regions D b)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K)

theorem retained (h : Retains a C D) (ha : Function.Injective a) : Good a (h.refines.hom T V p) :=
  ⟨fun _ => Or.inl rfl,ha,h.closed T V p,local_cover T p a h.cover⟩

def restrict (h : Retains a C D) (ha : Function.Injective a) (k : ℕ) :=
  LinearEquiv.ofBijective (Refinement.pull a k (h.refines.hom T V p)) ((retained T V p h ha).bijective k)

theorem restricts (h : Retains a C D) (ha : Function.Injective a) (k j x) :
    restrict T V p h ha k x ∈ flag (V.covering p) k j ↔ x ∈ flag (T.covering p) k j := by
  rw [←(retained T V p h ha).flag k j]
  exact ⟨by rintro ⟨y,hy,he⟩; rw [← (restrict T V p h ha k).injective he]; exact hy,
    fun hx => ⟨x,hx,rfl⟩⟩

variable (Z : Regions (both C D) b)

/-- Change of Čech cover via restriction from the union of
the two covers, on the actual intersection rings. -/
def compare (k : ℕ) :=
  (restrict Z T p (first C D) (Fin.castAdd_injective _ _) k).symm.trans
    (restrict Z V p (second C D) (Fin.natAdd_injective _ _) k)

theorem comparison (k j x) :
    compare T V p Z k x ∈ flag (V.covering p) k j ↔ x ∈ flag (T.covering p) k j := by
  rw [compare,LinearEquiv.trans_apply,restricts,←restricts Z T p (first C D) (Fin.castAdd_injective _ _) k j,
    LinearEquiv.apply_symm_apply]

include Z in
theorem strictness : Strict (T.covering p) ↔ Strict (V.covering p) :=
  ((retained Z T p (first C D) (Fin.castAdd_injective _ _)).strict).symm.trans
    (retained Z V p (second C D) (Fin.natAdd_injective _ _)).strict

end SharpPeriods.PureSubcover
