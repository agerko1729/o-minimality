module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import PeriodBoundaryOverlap.Equations
public import PeriodRelativeBettiDisc.Lift

@[expose] public section

/-!
# Logarithmic frames over Zariski open subsets of a compactification
-/

namespace SharpPeriods.BoundaryOverlap

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryCrossings

set_option autoImplicit false

noncomputable section

/-!
## Independence of the disc tests under equality of scheme-valued meromorphic points
-/

section d26agree

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X:Schemes.Space}[LocallyOfFiniteType X.hom]
 (U V:Op X) (p:FieldPoint X K)
 (G:Germ (Op.ring U))(H:Germ (Op.ring V))

theorem restriction (hv:V≤U)(ht:FieldPoint.ofMap U G.germ=p)(hu:FieldPoint.ofMap V H.germ=p) :
    (fun z=>Op.point U (G.point z))=ᶠ[𝓝[≠] 0](fun z=>Op.point V (H.point z)) := by
  let _ : Algebra.FiniteType ℂ (Op.ring U) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart U).ring)
  have hx : p.center∈V.val := hu ▸ FieldPoint.from_mem _ _
  have hy := FieldPoint.on_res p U (hv hx) V hv hx
  have hg : p.onRing U (hv hx)=G.germ := by subst p;exact FieldPoint.on_from _ _
  have hh : p.onRing V hx=H.germ := by clear ht;subst p;exact FieldPoint.on_from _ _
  rw [hh,hg] at hy
  have he : G.point=ᶠ[𝓝[≠] 0](fun z=>(H.point z).comp (Op.res U V hv)) :=
    RelativeBetti.Monodromy.joint fun a=>(G.germ_rep a).eq (H.germ_rep _) (hy a).symm
  filter_upwards [he] with z hz
  rw [hz,Op.point_res]

theorem agreement (ht:FieldPoint.ofMap U G.germ=FieldPoint.ofMap V H.germ) :
    (fun z=>Op.point U (G.point z))=ᶠ[𝓝[≠] 0](fun z=>Op.point V (H.point z)) := by
  let q := FieldPoint.ofMap U G.germ
  have hu : q.center∈U.val := FieldPoint.from_mem _ _
  have hv : q.center∈V.val := by unfold q;rw [ht];exact FieldPoint.from_mem _ _
  obtain ⟨B,hb,hB⟩ := Op.neighborhood (U.val ⊓ V.val) q.center ⟨hu,hv⟩
  let _ : Algebra.FiniteType ℂ (Op.ring B) := inferInstanceAs (Algebra.FiniteType ℂ (Op.chart B).ring)
  obtain ⟨A,ha⟩ := models (q.onRing B hb)
  have hq : FieldPoint.ofMap B A.germ=q := by rw [ha];exact Over.OverMorphism.ext (q.factors B hb)
  exact (restriction U B q G A (hB.trans inf_le_left) rfl hq).trans
    (restriction V B q H A (hB.trans inf_le_right) ht.symm hq).symm

variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J C:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ]K)(b:C.ring→ₐ[ℂ]K)
include h in
theorem intrinsic (he:FieldPoint.ofMap J.U a=FieldPoint.ofMap C.U b) :
    (BoundaryNearby.GoodF T D J a ↔ BoundaryNearby.GoodF T D C b) ∧
    (BoundaryNearby.GoodN T D J a ↔ BoundaryNearby.GoodN T D C b) := by
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨H,rfl⟩ := models b
  obtain ⟨t,f,hf⟩ := (BoundaryMixed.represent J.U G).exists
  have hv : Near f J.U G := .of_forall fun z hz=>hf ⟨z,hz⟩
  have hw : Near f C.U H := by
    filter_upwards [hv,agreement J.U C.U G H he] with z h₁ h₂ hz
    exact (h₁ hz).trans h₂
  have hx := BoundaryNearby.disc T D h J G f hv
  have hy := BoundaryNearby.disc T D h C H f hw
  exact ⟨hx.1.symm.trans hy.1,hx.2.symm.trans hy.2⟩

end d26agree

/-!
## Integral lifts through universally closed complex schemes
-/

section d26proper

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}

theorem extends_disc [UniversallyClosed Y.hom] (f:FieldPoint Y K) :
    ∃g:Schemes.affine O ⟶ Y,Schemes.specMap incl ≫ g=f := by
  have hp : ValuativeCriterion.Existence Y.hom := by
    have e : UniversallyClosed Y.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at e
    exact e.1
  let Q : ValuativeCommSq Y.hom := {
    R := O
    K := K
    i₁ := f.left
    i₂ := (Schemes.affine O).hom
    commSq := ⟨f.w.trans (Schemes.specMap incl).w.symm⟩ }
  let _ := hp Q
  exact ⟨Over.homMk Q.commSq.lift Q.commSq.fac_right, Over.OverMorphism.ext Q.commSq.fac_left⟩

theorem into_open {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R][IsLocalRing A]
    (g:Schemes.affine A ⟶ Y)(j:Schemes.affine R ⟶ Y)[IsOpenImmersion j.left]
    (h:g.left (IsLocalRing.closedPoint A)∈range j.left) :
    ∃p:R→ₐ[ℂ]A,Schemes.specMap p ≫ j=g := by
  have he : range g.left ⊆ range j.left := by
    rintro _ ⟨y,rfl⟩
    exact ((IsLocalRing.specializes_closedPoint y).map g.left.continuous).mem_open (IsOpenImmersion.isOpen_range _) h
  let f := Schemes.lift j g he
  exact ⟨Schemes.algebraMapOf f,by rw [Schemes.spec_recover]; exact Schemes.lift_fac _ _ he⟩

end d26proper

/-!
## Logarithmic frames over Zariski open subsets of a compactification
-/

section d26patch

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (i:Z⟶X)(j:Z⟶Y)

/-- A Zariski open comparison between the boundary chart and the given bundle. -/
structure Overlap {R:Type}[CommRing R][Algebra ℂ R][IsDomain R]
    {n r:ℕ}(u:Schemes.affine R ⟶ Y)(M:Model R n r l) where
  J : AlgebraicBundle.Chart D.image.M
  L : CommRingCat
  [algebra : Algebra ℂ L]
  f : R →ₐ[ℂ] L
  g : J.ring →ₐ[ℂ] L
  w : Schemes.affine L ⟶ Z
  [opened : IsOpenImmersion (Schemes.specMap f).left]
  left : Schemes.specMap f ≫ u=w ≫ j
  right : Schemes.specMap g ≫ enter J.U=w ≫ i
  frame : Algebraic T D J M f g
attribute [instance] Overlap.algebra Overlap.opened

/-- A smooth chart with logarithmic matrix and subbundles extending the flags. -/
structure Patch where
  R : CommRingCat
  [algebra : Algebra ℂ R]
  [domain : IsDomain R]
  [smooth : Algebra.Smooth ℂ R]
  u : Schemes.affine R ⟶ Y
  [opened : IsOpenImmersion u.left]
  n : ℕ
  r : ℕ
  M : Model R n r l
  principal : ∀z:PrimeSpectrum R,u.left z∈range j.left ↔ M.product∉z.asIdeal
  overlap : ∀z:PrimeSpectrum R,M.product∉z.asIdeal →
    ∃A:Overlap T D i j u M,z∈range (Schemes.specMap A.f).left
attribute [instance] Patch.algebra Patch.domain Patch.smooth Patch.opened

namespace Patch
variable {T D i j} (U:Patch T D i j) (a:U.R→ₐ[ℂ] K)

theorem punctured : U.M.toSystem.Good a ↔
    FieldPoint.center (Schemes.specMap a ≫ U.u)∈range j.left :=
  ((U.principal _).trans (basic a U.M.product)).symm

theorem identifies (hg:U.M.toSystem.Good a) :
    ∃(b:FieldPoint Z K)(J:AlgebraicBundle.Chart D.image.M)(p:J.ring→ₐ[ℂ] K),
      b ≫ j=Schemes.specMap a ≫ U.u ∧ b ≫ i=FieldPoint.ofMap J.U p ∧
      Nonempty (BoundaryCrossings.Matches T D J p U.M a 1) := by
  obtain ⟨A,hA⟩ := U.overlap _ ((basic a _).mpr hg)
  obtain ⟨v,hv⟩ := into_open (Schemes.specMap a) (Schemes.specMap A.f) hA
  have ha : v.comp A.f=a := Schemes.spec_inj (by rwa [Schemes.spec_comp])
  refine ⟨Schemes.specMap v ≫ A.w,A.J,v.comp A.g,?_,?_,?_⟩
  · rw [Category.assoc,←A.left,←Category.assoc,hv]
  · change _ = Schemes.specMap _ ≫ enter A.J.U
    rw [Category.assoc,←A.right,Schemes.spec_comp,Category.assoc]
  exact ha ▸ A.frame.compare v
end Patch

end d26patch

end
end SharpPeriods.BoundaryOverlap
