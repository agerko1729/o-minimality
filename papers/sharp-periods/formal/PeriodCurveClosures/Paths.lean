module

public import PeriodCurveClosures.Images

@[expose] public section

/-!
# A single tame path lies on a closed algebraic curve in the ambient scheme
-/

noncomputable section

namespace SharpPeriods.CurveClosures

open Set Function CategoryTheory AlgebraicGeometry Schemes
open TopologicalSpace (Closeds)
open DeligneClosedSupports (source inclusion support)
open DeligneCurveDimension (Small)
open DeligneDimensionOne (degree)
open scoped Schemes Classical Topology
set_option autoImplicit false

open AlgebraicBundleSheet (Emb Pt frame)
open Cycles.Chains (Simp tame)
open scoped AffineRings
variable {X:Space} [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
  {A:Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (j:affine A⟶X)
  (E:Emb A) {σ:Simp (Pt A) 1}

theorem path (s:σ∈tame (frame E).map 1) :
    ∃Z:Closeds X.left,Narrow (X:=X) Z ∧ ∀t,origin (along j (specMap (σ t)))∈Z := by
  let I := RingHom.ker (CurveAlgebraicity.functions σ)
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let P := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).toFinset
  let f (p:Ideal A) := specMap (Ideal.Quotient.mkₐ ℂ p)≫j
  let G (p:Ideal A) := closure (range (f p).left)
  have c : ∀p∈P,IsClosed (G p) := fun _ _ => isClosed_closure
  have b : ∀p∈P,Narrow (G p) := by
    intro p a
    have u : I.IsMinimalPrime p := by simpa [P] using a
    have := u.isPrime
    have : AlgebraicGeometry.IsIntegral (affine (A ⧸ p)).left :=
      (affine_isIntegral_iff (.of (A ⧸ p))).mpr inferInstance
    apply image (f p)
    rw [DeligneDimensionOne.affineDegree]
    exact CurveAlgebraicity.path E s p u.le
  refine ⟨⟨_,isClosed_biUnion_finset c⟩,finite_union G P c b,fun t => ?_⟩
  have := RingHom.ker_isPrime (σ t)
  have u : I≤RingHom.ker (σ t) := fun _ h => congrFun h t
  obtain ⟨p,a,r⟩ := Ideal.exists_minimalPrimes_le u
  let y := Ideal.Quotient.liftₐ p (σ t) (fun x h => r h)
  have v : y.comp (Ideal.Quotient.mkₐ ℂ p)=σ t := by ext; rfl
  apply mem_iUnion₂.mpr
  refine ⟨p,by simpa [P] using a,subset_closure ?_⟩
  refine ⟨origin (specMap y),?_⟩
  rw [←origin_along]
  change origin (specMap y≫_≫j)=origin (specMap (σ t)≫j)
  rw [←Category.assoc,←spec_comp,v]


end SharpPeriods.CurveClosures
