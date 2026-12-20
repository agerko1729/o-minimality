module

public import PeriodHodgeWeights.Graph
public import PeriodHodgeWeights.Holomorphic

@[expose] public section

/-!
# Transporting integral coordinates over each simplex
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

open AlgebraicBundle GeometricPeriods MixedComparison Hodge
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S}
  (D : Image P) {x y : Schemes.Point S} {r : ℕ}
open scoped AffineRings
variable {W : Flag P} (hw : RationalFlat W) (C : Chart D.M) (f g : Fin r → Fin C.r)

open RationalMorphism (base ambient place)
open Volumes (Copy)
open CurveComparison (number)
open Boxes (initial)
variable (hf : DefinableFrames D.F) (s : C.Pieces)
include hw hf

theorem simplex (T : Etale.Mesh (base C s) (base C s)) (L : T.Label) :
    RationalSections.D (fun z => z ∈ T.side L ∧ product D W C f g (place C s z) = number (initial z)) := by
  have hs : Stokes.Description.Described (· ∈ T.side L) := T.signs L
  have hc : AffineRings.CPoly (fun z : ambient C => number (initial z)) :=
    RationalSections.cnumber.copy (Copy.left ..)
  by_cases he : ∃ x : T.side L, Available D W r (place C s x.val)
  · obtain ⟨x,b,hb⟩ := he
    obtain ⟨H,ha,hz⟩ := RationalMorphism.meshHomotopy T L x (RationalMorphism.place_cont C s)
    let p := fun z : T.side L => place C s z.val
    let γ := RationalMorphism.route (p x) p H ha hz
    let w := fun i (y : T.side L) => move D (γ y) b i
    let v := fun i => RationalMorphism.vector C s (w i)
    have hv i := RationalMorphism.defined_vector C s (T.side_sub L) (hf C s) hs
      (RationalMorphism.moving D.F (p x) p H ha hz (b i))
    refine (test f g (v := v) hs hv hc).iff' fun z => and_congr_right fun hm => ?_
    let y : T.side L := ⟨z,hm⟩
    have ht : (fun i => v i z) = fun i => C.vector _ (w i y) :=
      funext fun i => RationalMorphism.vector_eq C s (w i) y
    rw [ht,product_eq D W C f g (fits_move D hw (γ y) b hb)]
    rfl
  refine ((RationalSections.D.signs hs).both
    (RationalSections.D.signs ((AffineRings.CPoly.const 0).eqv hc))).iff' fun z => and_congr_right fun hz => ?_
  rw [product_zero D W C f g (fun ht => he ⟨⟨z,hz⟩,ht⟩)]

theorem component : RationalSections.D (fun z => z ∈ base C s ∧
    field D C f g W (C.char s (Grid.join z)) = number (initial z)) := by
  let hb := Etale.base_test (k := 2) (C.part s) (C.part_signs s)
  obtain ⟨T⟩ := Etale.mesh hb hb
  refine (RationalMorphism.witness (simplex D hw C f g hf s T)).iff' fun x => ⟨?_,?_⟩
  · rintro ⟨L,hL,hv⟩; exact ⟨T.side_sub L hL,hv⟩
  rintro ⟨hx,he⟩
  obtain ⟨L,hL⟩ := mem_iUnion.mp (T.cover.subset hx)
  exact ⟨L,hL,he⟩

end SharpPeriods.HodgeWeights
