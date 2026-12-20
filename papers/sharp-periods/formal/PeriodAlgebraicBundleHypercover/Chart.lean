module

public import PeriodAlgebraicBundleCovariant
public import PeriodRelativeBettiTravel

@[expose] public section

/-! # Comparison with a partial range of homological degrees -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleCech
open AlgebraicBundleOrigin AlgebraicBundleCoherent AlgebraicBundleFaithful AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram
open AlgebraicBundleClasses
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M)
open AlgebraicBundleSmooth (coordinates computes limited)
variable {G : Diagram.Shape} (S : Rings C.ring G) (E : S.Presentation)
    (L : ∀j,j≤P.degree → Link S j P.p P.i (base D C) univ)
    (hr : RegularSingular D.F) (hp : ∀j,j≤P.degree → AlgebraicBundleAxial.Paths S j)
abbrev model : Model S P.degree where
  E := E
  paths := hp P.degree le_rfl
  X := X
  M := D.M
  F := D.F
  regular := hr
  C := C
  q := AlgHom.id ℂ C.ring
  H := bond D C (AlgHom.id ℂ _) (L P.degree le_rfl)
attribute [local instance] baseModule
variable [∀i,Algebra.Smooth C.ring (S.R i)]
def chart : S.H P.degree ≃ₗ[C.ring] C.sections :=
  (iso S (coordinates D C) (model D C S E L hr hp) (limited P S E (Op.chart C.U).enter _ (fun j h => hp j h.le) (fun j h => L j h.le))).trans C.frame.equivFun.symm
variable (w : S.H P.degree)
theorem agrees : Agrees D C S E (L P.degree le_rfl) w (chart D C S E L hr hp w) := by
  let V := model D C S E L hr hp
  let a := V.map (coordinates D C) w
  intro x b
  let c := D.dual (base D C x) ((L P.degree le_rfl).homology x b)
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

def Compares (e : S.H P.degree ≃ₗ[C.ring] C.sections) : Prop :=
  (∀w,Agrees D C S E (L P.degree le_rfl) w (e w)) ∧
  ∀i w,(D.F.affine C.U).apply ((coordinates D C).component i) (e w) = e (rate S (coordinates D C) P.degree i w)

include hr hp in
theorem comparison : ∃!e,Compares D C S E L e := by
  let f := chart D C S E L hr hp
  refine ⟨f,⟨agrees D C S E L hr hp,fun i w => derivative D C S E L hr hp w i⟩,fun g hg => ?_⟩
  apply LinearEquiv.ext
  intro v
  apply RationalMorphism.separates
  intro x hx b
  obtain ⟨y,rfl⟩ := onto D C hx
  obtain ⟨c,rfl⟩ := (D.dual _).surjective b
  obtain ⟨u,rfl⟩ := ((L P.degree le_rfl).homology y).surjective c
  rw [D.eval,D.eval]
  exact (hg.1 v y u).trans (agrees D C S E L hr hp v y u).symm

end SharpPeriods.AlgebraicBundleHypercover


end

/-! ## Hypercover transport and the bound on the next homological degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleBase GeometricDiagram
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open Hyperdescent.Pair
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  {N : ℕ} {X Y : Schemes.Space} {i : Y ⟶ X} {C : Hypercover.Pair i N N} {p : X ⟶ Schemes.affine K}
  (A : Layout C p) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  {U : Set (Schemes.affine K).left} (h : Supports C p U)
abbrev locus (U : Set (Schemes.affine K).left) : Set (Pt K) := {x | Schemes.origin (Schemes.specMap x) ∈ U}
def link (k : ℕ) (hk : k+2 ≤ N) : Link A.rings k p i (spec K) (locus U) where
  homology := A.linear hk
  travels {x y} γ hγ b c := by
    obtain ⟨v,rfl⟩ := ((A.rings.bundle.fiber x).identify k).surjective b
    obtain ⟨w,rfl⟩ := ((A.rings.bundle.fiber y).identify k).surjective c
    unfold Travel
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    have he := A.travels hk γ v w h hγ
    rw [← A.linear_apply hk x v,← A.linear_apply hk y w] at he
    exact he

omit [Algebra.FiniteType ℂ K] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
include h in
theorem bound (f : C(AlgebraicBundleTruncation.Time,Pt K)) (hf : ∀t,f t ∈ locus U) (k : ℕ) :
    AlgebraicBundleAxial.Bound A.rings f k := by
  let _ := RelativeBetti.Local.interval
  apply (AlgebraicBundleCech.Move.classes _ k).mp
  exact (A.frame.inclusion f (Schemes.continuous_spec.comp f.continuous) h hf 0 rfl k).2

variable {L : Type} [CommRing L] [Algebra ℂ L] {a : K →ₐ[ℂ] L}
  {T : Rings L (shape N)} {v : AlgebraicBundleBase.Morphism a A.rings T} (hv : v.Cartesian)
  (hu : MapsTo (pre a) univ (locus U))

include h hv hu in
theorem paths : AlgebraicBundleApproach.Surjects T := by
  intro f k
  apply AlgebraicBundleHorizontal.move hv k f
  exact bound A h ((pre a).comp f) (fun t => hu (mem_univ _)) k
end SharpPeriods.AlgebraicBundleHypercover


end

/-! ## The smooth pair resolution on an entire stable chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleCech
open AlgebraicBundleOrigin AlgebraicBundleCoherent AlgebraicBundleFaithful AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram
open AlgebraicBundleClasses
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : AlgebraicBundle.Chart D.M)

attribute [local instance] Hyperdescent.Pair.Layout.baseFinite baseModule
abbrev enter := (Op.chart C.U).enter
abbrev param := Schemes.pr₂ P.p (enter D C)
abbrev marked := Schemes.pullMap P.p (enter D C) P.i
variable {N : ℕ} (F : Hypercover.Pair (marked D C) N N) (A : Hyperdescent.Pair.Layout F (param D C))
    (h : Hyperdescent.Pair.Supports F (param D C) univ) (hk : P.degree+2 ≤ N)

local instance finite : LocallyOfFiniteType (Schemes.pull P.p (enter D C)).hom :=
  GeometricDirect.finite P.p (enter D C)
local instance compact : CompactSpace (Schemes.pull P.p (enter D C)).left :=
  GeometricDirect.compact P.p (enter D C)

abbrev rings : Rings C.ring (Hyperdescent.Pair.shape N) := A.rings
def links (j : ℕ) (hj : j ≤ P.degree) : Link (rings D C F A) j P.p P.i (base D C) univ :=
  (link A h j ((Nat.add_le_add_right hj 2).trans hk)).down
abbrev presentation : (rings D C F A).Presentation := fun i => AffineRings.affine ((rings D C F A).R i)

abbrev SmoothTerms {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G) :=
  ∀i,Algebra.Smooth K (S.R i)
variable [SmoothTerms (rings D C F A)]
theorem whole (hr : RegularSingular D.F) :
    ∃!e,Compares D C (rings D C F A) (presentation D C F A) (links D C F A h hk) e := by
  apply comparison D C (rings D C F A) _ _ hr
  exact fun j _ p => bound A h p (fun _ => mem_univ _) (j+1)

end SharpPeriods.AlgebraicBundleHypercover
