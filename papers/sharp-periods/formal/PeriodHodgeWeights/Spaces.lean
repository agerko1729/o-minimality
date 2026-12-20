module

public import PeriodHodgeWeights.Tiles

@[expose] public section

/-!
# Recovering the Betti subspace and all its algebraic sections
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open HodgeBundles HodgeComparison
variable (W : Flag P)

theorem space_eq (h : (fibers D W).Covered) (x : Schemes.Point S) :
    ((fibers D W).part h).space D.identify x = W x := by
  obtain ⟨T,hT⟩ := h (Schemes.origin x)
  obtain ⟨U,hx,k⟩ := Op.neighborhood (X := S) _ _ hT
  let p := (D.identify.toDR x).symm
  have he : (fibers D W x).map p.toLinearMap = W x := Submodule.map_comap_eq_of_surjective p.surjective _
  change Map.space (fibers D W).inclusion x D.identify = _
  rw [Map.Frame.spans _ _ _ (T.basis.restrict k) hx,← he,T.span x hT,Submodule.map_span,← range_comp]
  apply congrArg
  apply congrArg
  funext i
  change Fin T.n at i
  change D.identify.sectionClass (Map.app _ _ (T.frame k i)) x = _
  rw [T.frame_eq]
  exact congrArg p (MixedInverseImage.value_cut k _ _ hx)

def Realizes (A : Part D.M) := ∀ x,A.space D.identify x = W x

theorem realizes (hw : RationalFlat W) (hf : DefinableFrames D.F) :
    Realizes D W (part D W hw hf) := space_eq D W _

theorem sections {A : Part D.M} (h : Realizes D W A) (U : S.left.Opens) :
    (Map.app A.i U).range = (fibers D W).sections U := by
  ext v
  rw [MixedComparison.flag_iff D A v]
  exact forall_congr' fun x => imp_congr_right fun _ => by rw [h x]; rfl

theorem inclusions {Z : Flag P} {A B : Part D.M} (h : Realizes D W A) (k : Realizes D Z B) :
    A ≤ B ↔ W ≤ Z := by
  constructor
  · intro e x
    rw [← h x,← k x]
    exact Part.le_space _ _ _ e x
  intro e U
  rw [Part.sections,Part.sections,sections D W h,sections D Z k]
  exact fun v hv x hx => e x (hv x hx)

end SharpPeriods.HodgeWeights
