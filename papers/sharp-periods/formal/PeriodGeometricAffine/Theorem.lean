module

public import PeriodGeometricAffine.Integral
public import PeriodGeometricAffine.Chart
public import PeriodGeometricGlue.Local

@[expose] public section

/-!
# Existence at every point of an arbitrary smooth relative Betti stratum
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricAffine

open GeometricPeriods FreeConnection AlgebraicBundle
open scoped Schemes AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
  {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [IsDomain A]
    (j : space A ⟶ S) {n : ℕ} (C : Coframe.Coordinates ℂ A (Fin n))

theorem neighborhoods : GeometricGlue.Local P := by
  intro x
  let M : S.left.Modules := SheafOfModules.free (Fin 0)
  have : SheafOfModules.IsFiniteType M := by
    let G := SheafOfModules.free.generatingSections (R := S.left.ringCatSheaf) (Fin 0)
    exact ⟨⟨G.localGeneratorsData,⟨fun _ => ⟨inferInstanceAs (Finite (Fin 0))⟩⟩⟩⟩
  obtain ⟨T,hx,ht⟩ := integral_chart M x
  let v : space T.ring ⟶ S := (Op.chart T.U).enter
  have hv : range v.left = (T.U.val : Set S.left) := T.U.property.range_fromSpec
  obtain ⟨N,hl,hf,F,hg,he⟩ := realize P v (AffineArithmetic.coframe T.coordinates)
  exact ⟨space T.ring,GeometricDirect.affine_smooth,v,(Op.chart T.U).opened,N,hl,hf,F,hv.superset hx,hg,he⟩

structure Claims : Prop where
  affine : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
    {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [IsDomain A]
    (j : space A ⟶ S) {n : ℕ}, Coframe.Coordinates ℂ A (Fin n) → Realizes P j
  points : ∀ {S : Schemes.Space} [Smooth S.hom] (P : Pair S), GeometricGlue.Local P

theorem verified : Claims where
  affine := @realize
  points := @neighborhoods

end SharpPeriods.GeometricAffine
