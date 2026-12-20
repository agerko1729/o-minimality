module

public import PeriodAlgebraicBundleHypercover.Chart

@[expose] public section

/-! # From a basis of relative cohomology to global sections of a free sheaf -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle FreeConnection AlgebraicBundleRealization
attribute [local instance] baseModule
namespace Affine
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
variable {k : ℕ} (A : AlgebraicBundleCut.Ready S k)
def fields : (Fin A.r → K) ≃ₗ[K] S.H k :=
  LinearEquiv.ofBijective {toFun := basis A,map_add' := (basis A).map_add,map_smul' := mult A} (basis A).bijective

theorem reads (v : S.H k) : (fields A).symm v=GeometricDiagram.section_ A v := by
  apply (fields A).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (GeometricDiagram.expanded A v).symm

variable (M : (Schemes.affine K).left.Modules)
local instance algebra : Algebra ℂ (Op.ring (full K)) := (Op.chart (full K)).algebra
abbrev globals := Op.sections (full K) M
abbrev scalar : Module K (globals M) := Module.compHom (globals M) (fromRing (full K)).toRingHom
attribute [local instance] scalar
def standard (r : ℕ) : (Fin r → K) ≃ₗ[K] globals (sheaf K r) := by
  let f := fromRing (full K)
  let e := localFrame (full K) r
  let t : (Fin r → K) →ₗ[K] globals (sheaf K r) :=
    { toFun := section_
      map_add' := (copy f e).map_add
      map_smul' := copy_smul f e }
  exact LinearEquiv.ofBijective t ⟨AlgebraicBundleInverse.Parameter.faithful,AlgebraicBundleRestriction.sections K r⟩
variable {M} {N : (Schemes.affine K).left.Modules}
def cast (e : N ≅ M) : globals N ≃ₗ[K] globals M where
  toFun := e.hom.app ⊤
  invFun := e.inv.app ⊤
  left_inv x := congrArg (fun f : N ⟶ N => f.app ⊤ x) e.hom_inv_id
  right_inv x := congrArg (fun f : M ⟶ M => f.app ⊤ x) e.inv_hom_id
  map_add' x y := map_add (e.hom.val.app (.op ⊤)).hom x y
  map_smul' a x := by
    let t : globals N →ₗ[Op.ring (full K)] globals M := (e.hom.val.app (.op ⊤)).hom
    exact t.map_smul (fromRing (full K) a) x
end Affine
end SharpPeriods.AlgebraicBundleHypercover


end

/-! ## Period isomorphism of the de Rham presentation with any regular algebraic realization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle FreeConnection AlgebraicBundleRealization
attribute [local instance] baseModule
namespace Affine
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
open GeometricDirect (gaussManin)
open AlgebraicBundleCoherent (rate)
attribute [local instance] scalar algebra
variable [Smooth (Schemes.affine K).hom] [IsDomain K] [Algebra.Smooth ℂ K] [SmoothTerms S]
   {P : GeometricPeriods.Pair (Schemes.affine K)} (D : GeometricPeriods.Image P)
   (A : AlgebraicBundleCut.Ready S P.degree)
   (L : GeometricDiagram.Link S P.degree P.p P.i (GeometricDiagram.spec K) univ) (hD : RegularSingular D.F)
abbrev original := L.image A (connection A) (gaussManin A).2
theorem regular : RegularSingular (original A L).F :=
  (GeometricComparison.regular_iff _ gaussManin).mpr (L.arithmetic A _ _ (gaussManin A).1)
def chosen : (original A L).M ≅ D.M :=
  (GeometricComparison.compare gaussManin D _ hD (regular A L)).choose
theorem identifies : GeometricComparison.IsComparison D (original A L) (chosen D A L hD) :=
  (GeometricComparison.compare gaussManin D _ hD (regular A L)).choose_spec.1
def sections : S.H P.degree ≃ₗ[K] globals D.M :=
  ((fields A).symm.trans (standard A.r)).trans (cast (chosen D A L hD))

def Computes (e : S.H P.degree ≃ₗ[K] globals D.M) :=
  ∀ (E : S.Presentation) w x b,D.period (e w) x b =
    AlgebraicBundlePeriod.period S E (read x) P.degree w ((L.point x).symm b)
def Covariant (e : S.H P.degree ≃ₗ[K] globals D.M) :=
  ∀ (i : Fin A.n) (d : Derivation ℂ (Op.ring (full K)) (Op.ring (full K))),
      FormalConnection.Related (fromRing (full K)) (A.D.component i) d →
      ∀ w, (D.F.affine (full K)).apply d (e w)=e (rate S A.D P.degree i w)

theorem computes : Computes D L (sections D A L hD) := by
  intro E w x b
  let e := chosen D A L hD
  change D.period (e.hom.app ⊤ (section_ ((fields A).symm w))) x b=_
  rw [reads]
  exact ((identifies D A L hD).1.1 ⊤ _ x (by trivial) b).trans
    ((L.period A (connection A) (gaussManin A).2 w x b).trans (AlgebraicBundlePeriod.realize S E A _ w _).symm)

theorem covariant : Covariant D A (sections D A L hD) := by
  intro i d h w
  let e := chosen D A L hD
  let u := (fields A).symm w
  have hv : (connection A).apply (A.D.component i) u = (fields A).symm (rate S A.D P.degree i w) := by
    rw [AlgebraicBundleRealization.derivative]
    apply (fields A).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (sends A i u).trans (congrArg _ ((fields A).apply_symm_apply w))
  have he : ((original A L).F.affine (full K)).apply d (section_ u)=
      section_ ((connection A).apply (A.D.component i) u) :=
    flat_component A.D (connection A) _ (localFrame (full K) A.r) d h u
  exact ((identifies D A L hD).2.1 (full K) d (section_ u)).trans
    (congrArg (e.hom.app ⊤) (he.trans (congrArg section_ hv)))

include hD in
theorem comparison : ∃!e, Computes D L e ∧ Covariant D A e := by
  refine ⟨sections D A L hD,⟨computes D A L hD,covariant D A L hD⟩,fun e h => ?_⟩
  have : ∀i,Algebra.Smooth ℂ (S.R i) := fun i => Algebra.Smooth.comp ℂ K _
  let E : S.Presentation := fun i => AffineRings.affine (S.R i)
  apply LinearEquiv.ext
  intro w
  apply RationalMorphism.separates
  intro x _ u
  obtain ⟨b,rfl⟩ := (D.dual x).surjective u
  rw [D.eval,D.eval,h.1 E w x b,computes D A L hD E w x b]
end Affine
end SharpPeriods.AlgebraicBundleHypercover
