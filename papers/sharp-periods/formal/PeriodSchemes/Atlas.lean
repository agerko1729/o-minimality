module

public import PeriodSchemes.Algebras
public import PeriodSchemes.Family

@[expose] public section

/-!
# Canonical comparison with the diagram on complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Cech (Index setAt)

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
  (T : Regions C f) {K : Type} [CommRing K] [Algebra ℂ K]
  (p : X ⟶ affine K)

def chart (i : Index m) (x : (T.covering p).points i) := applyAt (T i).into x.val

theorem chart_range (i : Index m) : range (T.chart p i) =
    {x | origin x ∈ C.sectionAt (names i) ∧ (relative i → x ∈ range (along f))} := by
  rw [← (T i).image]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  rintro ⟨y,rfl⟩
  exact ⟨⟨y,show ⊥ ≤ RingHom.ker y.toRingHom from bot_le⟩,rfl⟩

theorem chart_base (i : Index m) (x : (T.covering p).points i) :
    algebraMapOf (T.chart p i x ≫ p) = (T.covering p).basePoint i x := by
  apply spec_inj
  rw [spec_recover]
  let y : Character (T i).ring := x.val
  change (specMap y ≫ (T i).into) ≫ p = specMap (y.comp (T.base p i))
  rw [spec_comp,base,spec_recover,Category.assoc]

theorem chart_comm (i j : Index m) (h : setAt i ⊆ setAt j) (x : (T.covering p).points j) :
    T.chart p i ((T.covering p).arrow i j h x) = T.chart p j x := by
  let y : Character (T j).ring := x.val
  change specMap (y.comp (T.restriction i j h)) ≫ (T i).into = specMap y ≫ (T j).into
  rw [spec_comp,restriction,spec_recover,Category.assoc,T.arrow_fac]

variable (E : AffineRings.Layout (T.covering p).cochains) (U : Set E.base.Ambient)

/-- The algebraic restriction maps, the chart images and the
scheme morphism to the base agree strictly on complex points. -/
def atlas : (T.covering p).Atlas E (family p E.base f C U) where
  chart := T.chart p
  embedding i := (T i).embedding.comp Topology.IsEmbedding.subtypeVal
  image t _ i := by
    ext x
    rw [locus_iff]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have hr := (T.chart_range p i).subset (mem_range_self y)
      exact ⟨(congrArg E.base.store (T.chart_base p i y)).trans hy,hr⟩
    rintro ⟨hx,hr⟩
    obtain ⟨y,rfl⟩ := (T.chart_range p i).superset hr
    exact ⟨y,(congrArg E.base.store (T.chart_base p i y)).symm.trans hx,rfl⟩
  comm := T.chart_comm p

def realization : (family p E.base f C U).Realization E.bundle := (T.atlas p E U).realize

end Regions
end SharpPeriods.Schemes
