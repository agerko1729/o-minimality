module

public import PeriodRelativeBettiGeometric.Assembly
public import PeriodRelativeBettiStrata.Affine
public import PeriodSchemes.Image
public import PeriodSchemes.Chart

@[expose] public section

/-!
# Equations of a relative locus and of a finite family of affine chart overlaps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry
open scoped Classical Schemes AffineRings

variable {X : Schemes.Space} [LocallyOfFiniteType X.hom] {n : ℕ}
  (C : Fin n → Schemes.Chart X)

def Model (i : Fin n) := Strata.Pt (C i).ring

instance (i : Fin n) : TopologicalSpace (Model C i) :=
  inferInstanceAs (TopologicalSpace (Strata.Pt (C i).ring))

def maps (i : Fin n) : Model C i → Schemes.Point X := (C i).map

theorem label_closed (D : Schemes.Chart X) {L : Set X.left} (hL : IsClosed L) :
    Strata.Decides (fun x => Schemes.origin (D.map x) ∈ L) := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ D.ring
  obtain ⟨T,hT⟩ := Schemes.finite_equations D.enter hL
  exact ⟨T,fun x y h => propext ((hT x).trans
    ((forall_congr' fun i => imp_congr_right (h i)).trans (hT y).symm))⟩

theorem labels {L : Set X.left} (hL : IsClosed L) (i : Fin n) :
    ∃ w : Finset (C i).ring, ∀ x y, Strata.Same w x y →
      Linked (Model C) (maps C) (Schemes.origin ⁻¹' L) i x y := by
  obtain ⟨S,hS⟩ := label_closed (C i) hL
  obtain ⟨T,hT⟩ := Strata.Decides.join Finset.univ
    (fun j x => Schemes.origin ((C i).map x) ∈ (C j).supportᶜ)
    (fun j _ => label_closed (C i) (C j).support_open.isClosed_compl)
  refine ⟨S ∪ T,fun x y h => ⟨iff_of_eq (hS x y (h.mono Finset.subset_union_left)),fun j => ?_⟩⟩
  change (C i).map x ∈ range (C j).map ↔ (C i).map y ∈ range (C j).map
  rw [(C j).image]
  exact not_iff_not.mp (iff_of_eq (hT x y (h.mono Finset.subset_union_right) j (Finset.mem_univ _)))

end SharpPeriods.RelativeBetti.Geometric
