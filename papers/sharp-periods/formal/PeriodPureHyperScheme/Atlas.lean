module

public import PeriodPureHyperScheme.Images
public import PeriodPureHyperScheme.Equations

@[expose] public section

/-! # The affine atlas and smoothness of the projective curve -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureHyperScheme
open SmoothProj Koszul Schemes PureCurve PureDouble PureHyperelliptic LaurentPolynomial
variable {g : ℕ} (H : Data g)

def wChart : PureProj.patch (p H) (basic (W g)) ≃ₐ[ℂ] H.R :=
  PureCone.identify (test H (wunit H)) H.u (PureCone.injective _ _ _) H.u_inj (imageW H)
def eChart : PureProj.patch (p H) (basic (E g)) ≃ₐ[ℂ] H.R :=
  PureCone.identify (test H (eunit H)) H.v (PureCone.injective _ _ _) (v_inj H) (imageE H)
def jChart : PureProj.patch (p H) (J g) ≃ₐ[ℂ] H.A :=
  AlgEquiv.ofBijective _ ⟨PureCone.injective _ _ _,imageJ H⟩

theorem w_eq (z) : H.u (wChart H z) = test H (wunit H) z := by
  rw [wChart,PureCone.identify_eq]

theorem e_eq (z) : H.v (eChart H z) = test H (eunit H) z := by
  rw [eChart,PureCone.identify_eq]

theorem j_eq : (jChart H).toAlgHom = test H (units H) := AlgHom.ext fun _ => rfl

def charts : PureProj.Charts (p H) (W g) (E g) H.u H.v where
  w := wChart H
  e := eChart H
  o := jChart H
  l := by
    rw [j_eq,PureCone.restrict (q H) _ (wunit H) (l g) (units H)]
    exact AlgHom.ext fun t => (w_eq H t).symm
  r := by
    rw [j_eq,PureCone.restrict (q H) _ (eunit H) (r g) (units H)]
    exact AlgHom.ext fun t => (e_eq H t).symm

def atlas : PureAtlas.Two (scheme H) H.u H.v :=
  PureProj.atlas (grading H) (p H) (standard H) (distinct g) (covered H) (charts H)

variable {Z : Space} {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
  {f k : R →ₐ[ℂ] A} (F : PureAtlas.Two Z f k)

def side : Bool → (affine R ⟶ Z) := fun b => if b then F.l else F.r

def opens : Scheme.OpenCover Z.left where
  I₀ := Bool
  X _ := (affine R).left
  f b := (side F b).left
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => (F.covered x).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩),?_⟩
    intro b;cases b
    · exact F.ro
    exact F.lo

include F in
theorem smooth_of_charts [Algebra.Smooth ℂ R] : Smooth Z.hom := by
  have : ∀i,IsAffine ((opens F).X i) := fun _ => inferInstanceAs (IsAffine (Spec (.of R)))
  refine HasRingHomProperty.of_source_openCover (P:=@Smooth) (opens F) fun b => ?_
  apply (HasRingHomProperty.iff_of_isAffine (P:=@Smooth)).mp
  change Smooth ((side F b).left ≫ Z.hom)
  rw [Over.w]
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ R)))
  rw [HasRingHomProperty.Spec_iff (P:=@Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

instance smooth : Smooth (morphism H).left := smooth_of_charts (atlas H)

end SharpPeriods.PureHyperScheme
