module

public import PeriodAlgebraicBundleFaithful
public import PeriodAlgebraicBundleOrdinary

@[expose] public section

/-! # Simultaneous models on neighborhoods of arbitrary prime ideals -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSmooth
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleCech
open AlgebraicBundleOrigin AlgebraicBundleCoherent AlgebraicBundleFaithful AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram
variable {X : Schemes.Space} [Smooth X.hom] (P : GeometricPeriods.Pair X)
    {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation)
abbrev change (j : ℕ) : GeometricPeriods.Pair X := {P with degree := j}
abbrev canonical (j : ℕ) := GeometricGlobal.image (change P j) 0

variable (f : Schemes.affine K ⟶ X)
theorem near (k : ℕ) (x : PrimeSpectrum K) :
    ∃b : K,b ∉ x.asIdeal ∧ ∀j:Fin k, ∃ C : AlgebraicBundle.Chart (canonical P j).M,
      Schemes.Inside f (Op.chart C.U).enter b := by
  choose C hC _ using fun j : Fin k =>
    AlgebraicBundle.shrink (canonical P j).M ⊤ (f.left x) (show f.left x ∈ (⊤ : X.left.Opens) from mem_univ _)
  let W := fun j : Fin k => f.left ⁻¹' ((C j).U.val : Set X.left)
  have ho : IsOpen (⋂j,W j) := isOpen_iInter_of_finite (fun j => (C j).U.val.isOpen.preimage f.left.continuous)
  have hx : x ∈ ⋂j,W j := mem_iInter.mpr hC
  obtain ⟨_,⟨b,rfl⟩,hb,he⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx ho
  exact ⟨b,hb,fun j => ⟨C j,(Schemes.inside_iff _ _ _).mpr (by
    rw [show range (Op.chart (C j).U).enter.left = (C j).U.val from (C j).U.property.range_fromSpec]
    exact he.trans (iInter_subset W j))⟩⟩

attribute [local instance] smooth_away
variable [Algebra.Smooth ℂ K] (hs : AlgebraicBundleApproach.Surjects S)
    (L : ∀j,Link S j P.p P.i (points f) univ)
include E in
theorem limited (k : ℕ) (hs : ∀j,j<k → AlgebraicBundleAxial.Paths S j)
    (L : ∀j,j<k → Link S j P.p P.i (points f) univ) : LocalModels S k := by
  intro I hI
  obtain ⟨b,hb,h⟩ := near P f k ⟨I,hI.isPrime⟩
  refine ⟨b,hb,fun j hj => ?_⟩
  obtain ⟨C,hC⟩ := h ⟨j,hj⟩
  let A := Schemes.Away b
  let u := (Op.chart C.U).enter
  let a := Schemes.restrict f u b hC
  let q := Schemes.algebraMapOf a
  have e (x : Pt A) : (points f).comp (pre (Schemes.localize b)) x=place C q x := by
    change Schemes.specMap (x.comp (Schemes.localize b)) ≫ f = Schemes.specMap (x.comp q) ≫ u
    rw [Schemes.spec_comp,Schemes.spec_comp,Category.assoc,Category.assoc,Schemes.spec_recover]
    exact congrArg (Schemes.specMap x ≫ ·) (Schemes.restrict_fac f u b hC).symm
  let W := ((L j hj).pull (cartesian A S) (mapsTo_univ _ univ)).relabel _ e
  exact ⟨{ E := presentation S A E
           paths := Model.carry (cartesian A S) (hs j hj)
           X := X
           M := (canonical P j).M
           F := (canonical P j).F
           regular := GeometricGlobal.regular (change P j) 0
           C := C
           q := q
           H := bond (canonical P j) C q W }⟩

include E hs L in
theorem models (k : ℕ) : LocalModels S k :=
  limited P S E f k (fun j _ => AlgebraicBundleAxial.paths S hs j) (fun j _ => L j)
end SharpPeriods.AlgebraicBundleSmooth


end

/-! ## Equivariant equivalence for smooth diagrams of affine algebras -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSmooth
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleCech
open AlgebraicBundleOrigin AlgebraicBundleCoherent AlgebraicBundleFaithful AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram
open AlgebraicBundleClasses
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M)
abbrev coordinates := AffineArithmetic.coframe C.coordinates
theorem computes (i : Fin C.n) (v : Fin C.r → C.ring) :
    (ArithmeticPullback.connection C (AlgHom.id ℂ C.ring) D.F).apply ((coordinates D C).component i) v =
      C.frame.equivFun ((D.F.affine C.U).apply ((coordinates D C).component i) (C.frame.equivFun.symm v)) := by
  let B := coordinates D C
  let e := FreeConnection.standard C.ring C.r
  let f := AlgHom.id ℂ C.ring
  let F := AffineArithmetic.free (D.F.affine C.U) C.frame
  have eq (w) : FreeConnection.copy f e w=w := funext (ArithmeticPullback.copy f w)
  have r := FreeConnection.flat_copy B F f e (B.component i) v
  simp only [eq] at r
  rw [Finset.sum_eq_single i] at r
  · have h : B.component i (f (B.x i))=1 := (B.dual i i).trans (ite_eq_left rfl)
    rw [h,one_smul] at r
    exact r
  · intro j _ hj
    have h : B.component i (f (B.x j))=0 := (B.dual i j).trans (ite_eq_right hj.symm)
    rw [h,zero_smul]
  simp
variable {G : Diagram.Shape} (S : Rings C.ring G) (E : S.Presentation)
    (L : ∀j,Link S j P.p P.i (base D C) univ)
    (hr : RegularSingular D.F) (hp : AlgebraicBundleApproach.Surjects S)
abbrev model : Model S P.degree where
  E := E
  paths := AlgebraicBundleAxial.paths S hp P.degree
  X := X
  M := D.M
  F := D.F
  regular := hr
  C := C
  q := AlgHom.id ℂ C.ring
  H := bond D C (AlgHom.id ℂ _) (L P.degree)
attribute [local instance] baseModule
variable [∀i,Algebra.Smooth C.ring (S.R i)]
def chart : S.H P.degree ≃ₗ[C.ring] C.sections :=
  (iso S (coordinates D C) (model D C S E L hr hp) (models P S E (Op.chart C.U).enter hp L _)).trans C.frame.equivFun.symm
variable (w : S.H P.degree)
theorem agrees : Agrees D C S E (L P.degree) w (chart D C S E L hr hp w) := by
  let V := model D C S E L hr hp
  let a := V.map (coordinates D C) w
  intro x b
  let c := D.dual (base D C x) ((L P.degree).homology x b)
  rw [← D.eval]
  change c.eval (C.frame.equivFun.symm a)=_
  rw [Module.Basis.equivFun_symm_apply,c.linear C.U (enters _ _ x)]
  exact (Finset.sum_congr rfl fun i _ => congrArg (· * c.eval (C.frame i))
    (AlgebraicBundleClasses.read D C x (a i))).trans (V.represents (coordinates D C) w x b)
theorem derivative (i : Fin C.n) :
    (D.F.affine C.U).apply ((coordinates D C).component i) (chart D C S E L hr hp w)=
      chart D C S E L hr hp (rate S (coordinates D C) P.degree i w) := by
  let B := coordinates D C
  let V := model D C S E L hr hp
  apply C.frame.equivFun.injective
  change C.frame.equivFun ((D.F.affine C.U).apply (B.component i) (C.frame.equivFun.symm _)) =
    C.frame.equivFun (C.frame.equivFun.symm _)
  rw [LinearEquiv.apply_symm_apply]
  exact (computes D C i (V.map B w)).symm.trans (V.derivative B i w)
end SharpPeriods.AlgebraicBundleSmooth
