module

public import PeriodSchemes.Chart
public import PeriodSchemes.Coordinates

@[expose] public section

/-!
# Polynomial projection to an affine base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open MvPolynomial

namespace Chart

variable {X : Space} {K : Type} [CommRing K] [Algebra ℂ K] (C : Chart X)
  (E : AffineRings.Affine C.ring) (p : X ⟶ affine K) (B : AffineRings.Affine K)

def param : Cech.ComplexMap (values E ⊥) (univ : Set (Sphere.CSpace B.number)) where
  count := 1
  piece _ := ⟨fun i => E.lift (algebraMapOf (C.enter ≫ p) (B.gen i)),1⟩
  landing _ _ _ _ := mem_univ _
  agrees _ _ _ _ _ _ := rfl

theorem param_iff (x : Character C.ring) (z : Sphere.CSpace B.number) :
    (C.param E p B).identifies (coords E x) z ↔ coords B (algebraMapOf (C.map x ≫ p)) = z := by
  have he : algebraMapOf (C.map x ≫ p) = x.comp (algebraMapOf (C.enter ≫ p)) := by
    apply spec_inj
    simp only [spec_comp,spec_recover]
    exact Category.assoc _ _ _
  have hv (i : Fin 1) : ((C.param E p B).piece i).value (coords E x) =
      coords B (algebraMapOf (C.map x ≫ p)) := by
    rw [he]
    funext j
    change eval (coords E x) (E.lift _) / eval (coords E x) 1 = _
    rw [eval_coords,map_one,div_one]
    rfl
  exact ⟨fun ⟨i,_,hi⟩ => (hv i).symm.trans hi,fun h => ⟨(0 : Fin 1),by simp [param],(hv 0).trans h⟩⟩

end Chart
end SharpPeriods.Schemes
