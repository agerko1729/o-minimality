module

public import PeriodCoverIndependence.Composition
public import PeriodCoverIndependence.Union

@[expose] public section

/-! # Arbitrary subordinate choices give the same comparison -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SharpPeriods.Schemes SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {l m : ℕ} {C : Cover X l} {D : Cover X m}
    {a : Fin m → Fin l} {b : Y ⟶ X} (h : Refines a C D)
    (T : Regions C b) (V : Regions D b) (Z : Regions (both C D) b)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (k : ℕ)

namespace Refines

include h in
theorem enlarged : Refines (Fin.append id a) C (both C D) := by
  intro i
  refine Fin.addCases (fun x => ?_) (fun y => ?_) i
  · simp only [both,Fin.append_left,id_eq,Set.Subset.rfl]
  simpa only [both,Fin.append_right] using h y

theorem via (x : Homotopy.Cohomology (T.covering p) k) : h.act T V p k x = compareVia T V Z p k x := by
  let A := (first C D).equiv Z T p (Fin.castAdd_injective _ _) k
  let B := (second C D).equiv Z V p (Fin.natAdd_injective _ _) k
  let z := h.enlarged.act T Z p k x
  have he : Fin.append id a ∘ Fin.castAdd m = id := funext fun y => Fin.append_left _ _ y
  have hf : Fin.append id a ∘ Fin.natAdd l = a := funext fun y => Fin.append_right _ _ y
  have hx : A z = x := by
    change (first C D).refines.act Z T p k (h.enlarged.act T Z p k x) = _
    rw [← comp,congr _ _ _ _ _ (self C) he,identity]
  have hy : B z = h.act T V p k x := by
    change (second C D).refines.act Z V p k (h.enlarged.act T Z p k x) = _
    rw [← comp,congr _ _ _ _ _ h hf]
  change h.act T V p k x = B (A.symm x)
  rw [← hy,← hx,A.symm_apply_apply]

variable [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion b.left]

theorem canonical : h.act T V p k = (compare T V p k).toLinearMap :=
  LinearMap.ext (h.via T V _ p k)

theorem bijective : Function.Bijective (h.act T V p k) := by
  rw [canonical]
  exact (compare T V p k).bijective

theorem unique {a' : Fin m → Fin l} (h' : Refines a' C D) : h.act T V p k = h'.act T V p k := by
  rw [canonical,canonical]

end Refines
end SharpPeriods.CoverIndependence


end

/-! # Coherence of comparisons across unrelated affine covers -/

noncomputable section
set_option autoImplicit false
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open SharpPeriods.Schemes SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.CoverIndependence

variable {X Y : Space} {l m n : ℕ} {C : Cover X l} {D : Cover X m} {E : Cover X n}
    {a : Fin l → Fin n} {t : Fin m → Fin n} {b : Y ⟶ X} (h : Refines a E C) (e : Refines t E D)
    (T : Regions C b) (V : Regions D b) (L : Regions E b) (Z : Regions (both C D) b)
    {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (k : ℕ)

include h e in
theorem Refines.join : Refines (Fin.append a t) E (both C D) := by
  intro i
  refine Fin.addCases (fun x => ?_) (fun y => ?_) i
  · simpa only [both,Fin.append_left] using h x
  simpa only [both,Fin.append_right] using e y

theorem via_from (x : Homotopy.Cohomology (L.covering p) k) :
    compareVia T V Z p k (h.act L T p k x) = e.act L V p k x := by
  let A := (first C D).equiv Z T p (Fin.castAdd_injective _ _) k
  let B := (second C D).equiv Z V p (Fin.natAdd_injective _ _) k
  let z := (h.join e).act L Z p k x
  have he : Fin.append a t ∘ Fin.castAdd m = a := funext fun y => Fin.append_left _ _ y
  have hf : Fin.append a t ∘ Fin.natAdd l = t := funext fun y => Fin.append_right _ _ y
  have hx : A z = h.act L T p k x := by
    change (first C D).refines.act Z T p k ((h.join e).act L Z p k x) = _
    rw [← Refines.comp,Refines.congr _ _ _ _ _ h he]
  have hy : B z = e.act L V p k x := by
    change (second C D).refines.act Z V p k ((h.join e).act L Z p k x) = _
    rw [← Refines.comp,Refines.congr _ _ _ _ _ e hf]
  change B (A.symm (h.act L T p k x)) = _
  rw [← hx,A.symm_apply_apply,hy]

variable [LocallyOfFiniteType X.hom] [IsAffineHom (pullback.diagonal X.hom)] [IsClosedImmersion b.left]

theorem compare_from (x : Homotopy.Cohomology (L.covering p) k) :
    compare T V p k (h.act L T p k x) = e.act L V p k x :=
  via_from h e T V L _ p k x

theorem via_eq : compareVia T V Z p k = compare T V p k := by
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨y,rfl⟩ := ((first C D).refines.bijective Z T p k).2 x
  rw [via_from (first C D).refines (second C D).refines,compare_from (first C D).refines (second C D).refines]

theorem compare_self : compare T T p k = LinearEquiv.refl K _ := by
  refine LinearEquiv.ext fun x => ?_
  exact ((Refines.self C).via T T _ p k x).symm.trans (Refines.identity T p k x)

theorem compose : (compare T V p k).trans (compare V L p k) = compare T L p k := by
  let H := both (both C D) E
  let W := H.regions b
  have hu := (first (both C D) E).refines.trans (first C D).refines
  have hv := (first (both C D) E).refines.trans (second C D).refines
  have hw := (second (both C D) E).refines
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨y,rfl⟩ := (hu.bijective W T p k).2 x
  rw [LinearEquiv.trans_apply,compare_from hu hv,compare_from hv hw,compare_from hu hw]

theorem inverse : (compare T V p k).symm = compare V T p k := by
  refine LinearEquiv.ext fun x => ?_
  apply (compare T V p k).injective
  rw [LinearEquiv.apply_symm_apply,← LinearEquiv.trans_apply,compose,compare_self]
  rfl

end SharpPeriods.CoverIndependence
