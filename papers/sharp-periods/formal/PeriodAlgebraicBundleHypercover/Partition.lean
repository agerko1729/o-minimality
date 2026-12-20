module

public import PeriodAlgebraicBundleHypercover.Sections

@[expose] public section

/-! # A single relative smooth diagram with bases in a finite range of degrees -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleSheet
open Subcover
variable (S : Rings K G)

def Range (p : K →ₐ[ℂ] L) (k : ℕ) := ∃ (U : Rings L G) (v : Morphism p S U),
  (∀ i,Algebra.Smooth L (U.R i)) ∧ v.Cartesian ∧ ∀j,j≤k → Nonempty (Ready U j)

variable [Algebra.FiniteType ℂ K] [IsDomain K] [∀ i,Algebra.Smooth ℂ (S.R i)]
theorem dense (k : ℕ) : ∃ a : K,a ≠ 0 ∧ ∀ b,a ∣ b → Algebra.IsStandardSmooth ℂ (Loc b) ∧
    Range S (put ℂ b) k := by
  obtain ⟨a,ha,h⟩ := AlgebraicBundleRealization.restrict S
  let B := Loc a
  let T := tensor B S
  have : IsDomain B := IsLocalization.Away.isDomain B ha
  have : Algebra.IsStandardSmooth ℂ B := (h a dvd_rfl).1
  have : ∀ i,Algebra.Smooth B (T.R i) := (h a dvd_rfl).2
  obtain ⟨I,_,⟨Y⟩⟩ := SmoothDescent.standard ℂ B
  let D := (Y.relabel (Fintype.equivFin I).symm).frame
  choose f hf p using fun i : Fin (k+1) => ready (S := T) D i
  let t := ∏i,f i
  have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
  obtain ⟨⟨z,d⟩,hd⟩ := IsLocalization.surj (Submonoid.powers a) t
  have hz : z ≠ 0 := by
    intro e
    apply ht
    apply (IsLocalization.map_units B d).mul_left_eq_zero.mp
    exact hd.trans ((congrArg (algebraMap K B) e).trans (map_zero _))
  refine ⟨a*z,mul_ne_zero ha hz,?_⟩
  rintro b ⟨y,hy⟩
  let r := z*y
  have hr : b = a*r := hy.trans (mul_assoc _ _ _)
  have hab : a ∣ b := ⟨r,hr⟩
  let C := Loc b
  let v := enlarge ℂ hab
  let _ := Localization.action v
  have := Localization.tower v
  have : IsLocalization.Away (put ℂ a r) C := AlgebraicBundleDescent.away ℂ hab hr
  have e : t ∣ put ℂ a r := by
    rw [show r=z*y from rfl,map_mul]
    exact (show t ∣ put ℂ a z from ⟨_,hd.symm⟩).mul_right _
  refine ⟨(h b hab).1,?_⟩
  rw [← enlarge_comp ℂ hab]
  refine ⟨tensor C T,(incl B S).comp (incl C T),smooth C T,(cartesian B S).comp (cartesian C T),fun j hj => ?_⟩
  let i : Fin (k+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  exact p i C _ ((Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans e)


end SharpPeriods.AlgebraicBundleHypercover


end

/-! ## Cartesian restrictions of a single smooth hypercover of an algebraic pair -/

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
open Schemes (Away localize)
structure Prepared (k : ℕ) (b : K) where
  enough : k+2 ≤ N
  U : Set (Schemes.affine K).left
  support : Supports C p U
  into : MapsTo (pre (localize b)) univ (locus U)
  ring : Rings (Away b) (shape N)
  map : AlgebraicBundleBase.Morphism (localize b) A.rings ring
  cartesian : map.Cartesian
  [smooth : SmoothTerms ring]
  deRham : ∀ j,j≤k → AlgebraicBundleCut.Ready ring j
attribute [instance] Prepared.smooth

theorem prepare [IsDomain K] (k : ℕ) (hk : k+2 ≤ N) :
    ∃a : K,a ≠ 0 ∧ ∀b,a ∣ b → Algebra.IsStandardSmooth ℂ (Away b) ∧ Nonempty (Prepared A k b) := by
  obtain ⟨c,hc,hu⟩ := Hyperdescent.Pair.generic C p
  have : ∀i,Algebra.Smooth ℂ (A.rings.R i) := A.smooth
  obtain ⟨z,hz,h⟩ := dense A.rings k
  refine ⟨c*z,mul_ne_zero hc hz,fun b hb => ?_⟩
  obtain ⟨hs,T,v,ht,hv,he⟩ := h b ((dvd_mul_left z c).trans hb)
  have hB : MapsTo (pre (localize b)) univ (locus (principal c)) := fun x hx =>
    (principal_iff _ c).mpr (GeometricDirect.away ((dvd_mul_right c z).trans hb) hx)
  have := ht
  exact ⟨hs,⟨⟨hk,principal c,hu,hB,T,v,hv,fun j hj => (he j hj).some⟩⟩⟩

variable {A} {b : K} {k : ℕ} (Z : Prepared A k b)
omit [Algebra.FiniteType ℂ K] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left] in
theorem Prepared.paths : AlgebraicBundleApproach.Surjects Z.ring :=
  AlgebraicBundleHypercover.paths A Z.support Z.cartesian Z.into
abbrev Prepared.link (j : ℕ) (hj : j≤k) :=
  AlgebraicBundleHypercover.link A Z.support j ((Nat.add_le_add_right hj 2).trans Z.enough)
end SharpPeriods.AlgebraicBundleHypercover


end

/-! ## A finite frontier partition with explicit smooth affine resolutions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHypercover
open CategoryTheory AlgebraicGeometry RelativeBetti.Geometric GeometricStrata GeometricDiagram
open scoped Topology AffineRings Schemes AlgebraicGeometry
open AlgebraicBundleDiagram AlgebraicBundleSheet
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X)
  [IsClosedImmersion i.left] (k : ℕ)
structure Resolved where
  chart : Site S
  a : chart.R
  nonzero : a ≠ 0
  [standard : Algebra.IsStandardSmooth ℂ (Schemes.Away a)]
  [smooth : Smooth (Schemes.affine (Schemes.Away a)).hom]
  pair : Hypercover.Pair (Schemes.pullMap p chart.enter i) (k+2) (k+2)
  model : Prepared (Hyperdescent.Pair.standard pair (Schemes.pr₂ p chart.enter)) k a
attribute [instance] Resolved.standard Resolved.smooth
namespace Resolved
variable {p i k} (Z : Resolved p i k)
abbrev site := Z.chart.shrink Z.a Z.nonzero
abbrev piece : Piece S := @Site.piece S (site Z) Z.smooth
local instance finite : LocallyOfFiniteType (Schemes.pull p Z.chart.enter).hom :=
  GeometricDirect.finite p Z.chart.enter
local instance compact : CompactSpace (Schemes.pull p Z.chart.enter).left :=
  GeometricDirect.compact p Z.chart.enter
abbrev link (j : ℕ) (hj : j≤k) : Link Z.model.ring j p i (points Z.site.enter) univ :=
  (Z.model.link j hj).down.restrict Z.model.cartesian Z.model.into
end Resolved

def Fiber (T : Piece S) := ∃Z : Resolved p i k,Z.piece=T

omit [LocallyOfFiniteType S.hom] [CompactSpace S.left] in
theorem builds : Generic (Fiber p i k) (Supports p i) := by
  apply GeometricStrata.generic
  intro A _
  have := GeometricDirect.finite p A.enter
  have := GeometricDirect.compact p A.enter
  obtain ⟨C⟩ := Hypercover.closed (Schemes.pullMap p A.enter i) (k+2)
  let M := Hyperdescent.Pair.standard C (Schemes.pr₂ p A.enter)
  obtain ⟨a,ha,h⟩ := prepare M k le_rfl
  obtain ⟨hs,⟨Z⟩⟩ := h a dvd_rfl
  have := hs
  have ht : Smooth (Schemes.affine (Schemes.Away a)).hom := GeometricDirect.affine_smooth
  exact ⟨a,ha,ht,⟨A,a,ha,C,Z⟩,rfl⟩

theorem partition : ∃ D : Partition S univ,∀ T∈D.pieces,Fiber p i k T ∧ Supports p i T.support :=
  (builds p i k).all (selectable p i)

end SharpPeriods.AlgebraicBundleHypercover
