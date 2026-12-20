module

public import PeriodGeometricSphere.Domain

@[expose] public section

/-!
# Paths in the right half plane transport the actual sphere class
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricSphere

open scoped Schemes
open AlgebraicBundle GeometricStrata SharpLN.LN
open Sphere AlgSphere
variable {a n q : ℕ} (P : Sphere.System a n q)

scoped instance (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    LocallyOfFiniteType (Schemes.affine A).hom :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

def scalar (t : RealSpace (a+a)) : Hodge.Vec 1 := fun _ => P.period (Sphere.read t)

theorem graph : Cycles.mapGraph (Locus.domain (locus P)) (Grid.split ∘ scalar P) = P.graph := by
  rw [domain]
  apply congrArg (Cycles.mapGraph P.branch)
  funext t i
  fin_cases i <;> rfl

def weight (hn : 0 < n) : Values (proj P) (mark P) n (a+a) 1 :=
  fun _ x c _ => (regions P).period (proj P) (data P) (intrinsic P hn) x c

set_option maxHeartbeats 1200000 in
theorem continued (hn : 0 < n) : Continued (proj P) (mark P) n (locus P) (weight P hn) (scalar P) := by
  rintro ⟨⟨u,x⟩,hu,hx⟩
  change x = basePoint u at hx
  subst x
  refine ⟨betti P ⟨u,hu⟩,?_⟩
  rintro ⟨⟨v,y⟩,hv,hy⟩ γ
  change y = basePoint v at hy
  subst y
  refine ⟨betti P ⟨v,hv⟩,?_,funext fun _ => betti_period P ⟨v,hv⟩ hn⟩
  let δ : Path u v := γ.map (continuous_fst.comp continuous_subtype_val)
  have h : γ.map (Locus.up (locus P)).continuous = δ.map continuous_base := by
    apply Path.ext
    funext t
    exact (γ t).prop.2
  rw [h]
  exact betti_travels P ⟨u,hu⟩ ⟨v,hv⟩ δ fun t => (γ t).prop.1

end SharpPeriods.GeometricSphere
