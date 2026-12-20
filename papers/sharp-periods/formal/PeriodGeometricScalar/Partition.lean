module

public import PeriodGeometricScalar.Piece

@[expose] public section

/-!
# Separating the points of the base from real parameter restrictions
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricScalar

open GeometricPeriods AlgebraicBundle Volumes Stokes.Description
open SharpLN.LN SharpLN.Filtration Converse
open scoped Schemes

open Boxes
variable {S : Schemes.Space} {j : ℕ}

variable [Smooth S.hom] {P : Pair S} (D : Image P) {k v : ℕ} {L : Assignment} {R : Selection}
  {U : Locus.Domain S k} {a : Reading P k v} {f : RealSpace k → Hodge.Vec v}
  (W : Window S j) (s : Fin v → Op.sections W.U D.M) (J : Set (RealSpace (k+(j+j))))

def Window.restrict (Y : Set (RealSpace (j+j))) (h : Y ⊆ W.Y) (hY : Described (· ∈ Y)) :
    Window S j where
  U := W.U
  coord := W.coord
  Y := Y
  semi := hY
  point := ⟨fun z => W.point ⟨z.val,h z.prop⟩,
    W.point.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  mem _ := W.mem _
  atPoint z x hx := W.atPoint ⟨z.val,h z.prop⟩ x hx

theorem on_window (hL : Reads R L) (hD : R D) (hb : Branch P U a f) (hj : Described (· ∈ J))
    (h : Situated D (U := U) (a := a) W s J) :
    Def L (Cycles.mapGraph (initial '' J) (Grid.split ∘ f)) := by
  obtain ⟨I,hI,hi⟩ := cells W.semi
  let T (Y : Set (RealSpace (j+j))) := J ∩ suffix ⁻¹' Y
  have hu : J = ⋃ Y ∈ I,T Y := by
    ext z
    simp only [mem_iUnion,T,mem_inter_iff,mem_preimage]
    constructor
    · intro hz
      have ht := (h z hz).choose
      rw [hI] at ht
      obtain ⟨Y,hy,he⟩ := mem_iUnion₂.mp ht
      exact ⟨Y,hy,hz,he⟩
    · rintro ⟨_,_,hz,_⟩
      exact hz
  apply image_union J _ I T hu
  intro Y hY
  obtain ⟨hy,ht⟩ := hi Y hY
  have sub : Y ⊆ W.Y := hI.superset.trans' (subset_iUnion₂_of_subset Y hY Subset.rfl)
  let B := W.restrict Y sub ht
  have sem : Described (· ∈ T Y) := hj.both (ht.pull (Tuple.copy (Copy.right k (j+j))))
  obtain ⟨M,hM,hm⟩ := cells sem
  apply image_union (T Y) _ M id hM
  intro Z hZ
  apply on_piece D B s Z hL hD hb hy (hm _ hZ).1 (hm _ hZ).2
  intro z hz
  have he : z ∈ T Y := hM.superset (mem_iUnion₂.mpr ⟨Z,hZ,hz⟩)
  exact ⟨he.2,(h z he.1).choose_spec⟩

end SharpPeriods.GeometricScalar
