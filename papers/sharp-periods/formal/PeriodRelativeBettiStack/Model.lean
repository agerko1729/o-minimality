module

public import PeriodRelativeBettiStack.Characters
public import PeriodRelativeBettiStack.Augment
public import PeriodRelativeBettiStack.Natural

@[expose] public section

/-!
# The affine layout and the corresponding singular stack are homeomorphic
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.DiagramStack

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes Hypercover AlgebraicBundleDiagram DiagramCover Hyperdescent
open scoped Schemes AffineRings
variable {G : Diagram.Shape} {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)] {N : ℕ} (M : Resolution S N) (x : Character K)
  (i j : G.Node) (e : G.Edge i j) {n : ℕ}

open Hyperdescent.Stack

namespace Fiber

abbrev targets : (tower S M x).Target N := fun c h => target S M x c.1 (n := c.2+1) h

theorem atEdge (c b : Column G) (hc : c.2 < N) (hb : b.2 < N) (e : Column.Edge G c b)
    (z : ((tower S M x).fragment N).atCol b) :
    (view S M x c.1 (n := c.2+1) hc (((tower S M x).fragment N).atEdge c b hb e z)).val =
      (view S M x b.1 (n := b.2+1) hb z).val ≫ (ladder S M).atEdge c b hb e := by
  obtain ⟨i,n⟩ := c
  obtain ⟨j,m⟩ := b
  rcases Column.cases' G e with eq | ⟨eq,he⟩
  · change m = n at eq
    subst m
    obtain ⟨u,rfl⟩ := (Column.same G i j n).surjective e
    rw [Ladder.atEdge_same,Ladder.atEdge_same]
    exact horizontal_view S M x i j u (n := n+1) hc z
  change j = i at eq
  change m = n+1 at he
  subst j
  subst m
  obtain ⟨u,rfl⟩ := (Column.next G i n).surjective e
  rw [Ladder.atEdge_next,Ladder.atEdge_next]
  exact face_view S M x i (n := n+1) hb u z

end Fiber

namespace Layout
variable {S M} (A : Layout S M) (r t : (shape G N).Node)

def convert : Character (A.R r) ≃ₜ Point ((ladder S M).term r) :=
  (affineHomeo _).trans (pointHomeo (A.iso r))

theorem maps_point (e : (shape G N).Edge r t) (y : Character (A.R t)) :
    A.convert r (A.rings.pointMap r t e y) = along ((ladder S M).arrow r t e) (A.convert t y) := by
  change specMap (y.comp (A.pull ((ladder S M).arrow r t e))) ≫ (A.iso r).hom =
    (specMap y ≫ (A.iso t).hom) ≫ _
  rw [spec_comp,A.pull_spec]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem projects (y : Character (A.R r)) :
    along (parameter S M r) (A.convert r y) = specMap (A.rings.projection r y) := by
  change (specMap y ≫ (A.iso r).hom) ≫ _ = specMap (y.comp (A.param r))
  rw [Category.assoc,spec_comp,Layout.param,spec_recover]

def intoFiber : (A.rings.bundle.fiber x).X r ≃ₜ Pair.Base.locus (parameter S M r) (specMap x) :=
  (A.convert r).subtype (fun y => by
    change A.rings.projection r y = x ↔ along (parameter S M r) (A.convert r y) = specMap x
    rw [projects,spec_inj.eq_iff])

def realizer : (A.rings.bundle.fiber x).X r ≃ₜ ((Fiber.tower S M x).system N).X r :=
  (A.intoFiber x r).trans (Fiber.view S M x (base r) (n := index r+1) (slot_le G N r)).symm

theorem realizer_apply (y : (A.rings.bundle.fiber x).X r) :
    (Fiber.view S M x (base r) (n := index r+1) (slot_le G N r) (A.realizer x r y)).val =
      A.convert r y.1 := congrArg Subtype.val ((Fiber.view S M x (base r) (n := index r+1)
        (slot_le G N r)).apply_symm_apply (A.intoFiber x r y))

def model : Pair.Model (A.rings.bundle.fiber x) ((Fiber.tower S M x).system N) where
  homeo := A.realizer x
  law r t e z := by
    apply (Fiber.view S M x (base r) (n := index r+1) (slot_le G N r)).injective
    apply Subtype.ext
    rw [realizer_apply]
    refine (A.maps_point r t e z.1).trans ?_
    exact (congrArg (along ((ladder S M).arrow r t e)) (A.realizer_apply x t z).symm).trans
      (Fiber.atEdge S M x _ _ (slot_le G N r) (slot_le G N t) e _).symm

theorem model_apply (y : (A.rings.bundle.fiber x).X r) :
    A.augment r x y = (Fiber.tower S M x).read N (Fiber.targets S M x) r ((A.model x).homeo r y) := by
  apply Subtype.ext
  apply spec_inj
  change specMap (y.1.comp ((A.origin r).restrictScalars ℂ)) =
    specMap (Fiber.target S M x (base r) (n := index r+1) (slot_le G N r) (A.realizer x r y)).val
  rw [spec_comp,A.origin_spec,Fiber.target_apply,realizer_apply]
  exact (Category.assoc _ _ _).symm

end Layout

namespace Layout
variable {S M} (A : Layout S M) [Algebra.FiniteType ℂ K] {k : ℕ}

theorem computes (hk : k+2 ≤ N) (y : Character K) :
    Computes (S.bundle.fiber y) (A.rings.bundle.fiber y) (fun j => A.augment j y) k := by
  let T := Fiber.tower S M y
  let B := A.model y
  have hd : (T.system N).Cancel := model_cancel B (A.rings.fiber_cancel y)
  have h := T.computes N (Fiber.targets S M y) hk (fun i => Fiber.first S M y i (by omega))
    (S.fiber_cancel y) hd (fun i => Fiber.exact' S M y i)
  exact move B (A.model_apply y) h

def linear (hk : k+2 ≤ N) (y : Character K) :
    (A.rings.bundle.fiber y).Betti k ≃ₗ[ℂ] (S.bundle.fiber y).Betti k := (A.computes hk y).equiv

end Layout

end SharpPeriods.DiagramStack
