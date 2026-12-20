module

public import PeriodAlgebraicBundleHorizontal.Pull

@[expose] public section

/-! # Localizing the error in a derivative identity -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHorizontal
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
open AlgebraicBundleCoherent (Model)
open AlgebraicBundleWitness (Witness)
open AlgebraicBundleRealization.Coordinates (old)
open Schemes (Away localize)
attribute [local instance] smooth_away
variable {S} (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open AlgebraicBundleCoherent
def error (i : Fin n) (w z : S.H k) :=
  V.flat.apply (D.component i) (V.map D w) - V.map D z
theorem move_error (a : K) (i : Fin n) (w z : S.H k) :
    error (V.tensor (Away a)) (old D a) i ((incl (Away a) S).coho k w) ((incl (Away a) S).coho k z) = localize a ∘ error V D i w z := by
  open FreeConnection in
  let f := localize a
  let e := standard (Away a) V.size
  let q := copy f e
  have hc (v) : q v = f ∘ v := funext (ArithmeticPullback.copy f v)
  have h (v) : q (V.flat.apply (D.component i) v) =
      (V.tensor (Away a)).flat.apply ((old D a).component i) (q v) :=
    FreeConnection.natural _ _ V.q _ _ f e q (copy_smul f e) (copy_standard f e) _ (related D a i) v
  have m (u) : (V.tensor (Away a)).map (old D a) ((incl (Away a) S).coho k u) = q (V.map D u) :=
    (V.change D _ _ u).trans (hc _).symm
  rw [← hc,error,error,m,m,map_sub,h]

variable {L : Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] {T : Rings L G} {a : K →ₐ[ℂ] L}
    {u : AlgebraicBundleBase.Morphism a S T} (h : u.Cartesian) (J : T.Presentation)

omit [Algebra.Smooth ℂ L] [Algebra.Smooth ℂ K] in
include h in
theorem move (l : ℕ) (p : C(AlgebraicBundleTruncation.Time,Pt L))
    (hs : AlgebraicBundleAxial.Bound S ((pre a).comp p) l) : AlgebraicBundleAxial.Bound T p l := by
  let v := (pre a).comp p
  let f := S.bundle.includeAt v (S.joint _) 0 rfl
  let g := T.bundle.includeAt p (T.joint _) 0 rfl
  open AlgebraicBundleCech.Move in
  apply (classes g l).mp
  apply (square _ _ (Equiv.ofBijective _ ((h.fiber (p 0)).classes l))
    (Equiv.ofBijective _ ((h.family p p.continuous).classes l)) ?_).mpr ((classes f l).mpr hs)
  intro b
  change (u.family p).classes l (g.classes l b) = f.classes l ((u.fiber _).classes l b)
  rw [← Diagram.System.Morphism.classes_comp,← Diagram.System.Morphism.classes_comp]
  rfl


end SharpPeriods.AlgebraicBundleHorizontal


end

/-! ## Principal opens with smooth resolution terms and stable transport -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHorizontal
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
open AlgebraicBundleCoherent (Model)
open AlgebraicBundleWitness (Witness)
open AlgebraicBundleRealization.Coordinates (old)
open Schemes (Away localize)
attribute [local instance] smooth_away
open DiagramCover DiagramStack Hyperdescent
variable {S} [∀i,Algebra.FiniteType ℂ (S.R i)] {N : ℕ} {M : Resolution S N} (A : DiagramStack.Layout S M)
structure Patch (k : ℕ) where
  b : K
  ne : b ≠ 0
  support : A.Supports (Pair.principal b)
  T : Rings (Away b) (Hyperdescent.Stack.shape G N)
  u : AlgebraicBundleBase.Morphism (localize b) A.rings T
  cart : u.Cartesian
  [smooth : ∀i,Algebra.Smooth (Away b) (T.R i)]
  basis : AlgebraicBundleCut.Ready T k
attribute [instance] Patch.smooth

theorem exists_patch [IsDomain K] (k : ℕ) : Nonempty (Patch A k) := by
  obtain ⟨U,hU,⟨z,hz,_⟩,he⟩ := A.selectable univ ⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum K),mem_univ _⟩
  obtain ⟨_,⟨q,rfl⟩,hz',h⟩ := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := K)).exists_subset_of_mem_open hz hU
  have hq : q ≠ 0 := by
    intro hq
    subst q
    exact ((PrimeSpectrum.mem_basicOpen (0 : K) z).mp hz') (Ideal.zero_mem _)
  obtain ⟨c,hc,H⟩ := AlgebraicBundleRealization.dense A.rings k
  let d := c*q
  obtain ⟨_,T,u,hs,hu,⟨B⟩⟩ := H d (dvd_mul_right c _)
  have := hs
  refine ⟨⟨d,mul_ne_zero hc hq,he _ ?_,T,u,hu,B⟩⟩
  intro v hv
  refine ⟨h ((PrimeSpectrum.mem_basicOpen q v).mpr ?_),mem_univ _⟩
  intro e
  exact (PrimeSpectrum.mem_basicOpen d v).mp hv (v.asIdeal.mul_mem_left c e)

namespace Patch
variable {A} (Z : Patch A k)
abbrev E' : Z.T.Presentation := fun i =>
  have : Algebra.Smooth ℂ (Z.T.R i) := Algebra.Smooth.comp ℂ (Away Z.b) _
  AffineRings.affine (Z.T.R i)

omit [Algebra.Smooth ℂ K] in
theorem into : MapsTo (pre (localize Z.b)) univ {x | x Z.b≠0} :=
  fun z _ => ((IsLocalization.Away.isUnit_of_dvd Z.b dvd_rfl).map z).ne_zero

omit [Algebra.Smooth ℂ K] in
theorem paths (l : ℕ) : AlgebraicBundleAxial.Paths Z.T l := by
  let _ := RelativeBetti.Local.interval
  intro p
  let v := (pre (localize Z.b)).comp p
  apply move Z.cart (l+1) p
  exact (Entries.inclusion A.rings v v.continuous Z.support.2
    (fun t => (Pair.principal_iff (v t) Z.b).mpr (Z.into (mem_univ (p t)))) 0 rfl (l+1)).2

variable (hk : k+2 ≤ N)
abbrev aug (w : S.H k) : AlgebraicBundleOrigin.Origin S E w where
  b := Z.b
  ne := Z.ne
  shape := Hyperdescent.Stack.shape G N
  T := A.rings
  F := fun i => AffineRings.affine (A.rings.R i)
  u := A.cohomology k w
  L := A.linear hk
  along γ hγ a c he := (A.works Z.support k hk _ _ γ (fun i => (Pair.principal_iff (γ i) Z.b).mpr (hγ i)) a c).mpr he
  pairs x _ u := DiagramStack.agrees S E M A _ hk x w u

abbrev model (V : Model S k) : Model Z.T k where
  E := Z.E'
  paths := Z.paths k
  X := V.X
  M := V.M
  F := V.F
  regular := V.regular
  C := V.C
  q := (localize Z.b).comp V.q
  H := (Bond.origin (Z.aug V.E hk 0) V.H).pull Z.cart Z.into

end Patch
end SharpPeriods.AlgebraicBundleHorizontal


end

/-! ## On a single dense open all periods lift to a free smooth hypercover cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleHorizontal
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
open AlgebraicBundleCoherent (Model)
open AlgebraicBundleWitness (Witness)
open AlgebraicBundleRealization.Coordinates (old)
open Schemes (Away localize)
attribute [local instance] smooth_away
open DiagramCover DiagramStack Hyperdescent
variable {S} [∀i,Algebra.FiniteType ℂ (S.R i)] {N : ℕ} {M : Resolution S N} (A : DiagramStack.Layout S M)
namespace Patch
variable {A} (Z : Patch A k) (hk : k+2 ≤ N) (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
def lift : S.H k →ₗ[ℂ] Z.T.H k := (Z.u.coho k).comp (A.cohomology k)

theorem value (w : S.H k) :
    (Z.model hk V).map (old D Z.b) (Z.lift w) = localize Z.b ∘ V.map D w := by
  funext i
  apply RationalSections.coordinate_ext (AffineArithmetic.coordinates (old D Z.b))
  intro x
  change x ((Z.model hk V).section_ (old D Z.b) (Z.lift w) i) = (pre (localize Z.b) x) (V.section_ D w i)
  rw [Model.coord,Model.coord]
  let L := Z.aug V.E hk w
  exact ((Bond.origin L V.H).pull_value L.F L.u Z.cart Z.into Z.E' x i).trans
    (V.H.origin_value L _ (Z.into (mem_univ x)) i)

theorem bijective [IsDomain K] : Bijective ((Z.model hk V).map (old D Z.b)) := by
  have := IsLocalization.Away.isDomain (Away Z.b) Z.ne
  let B : AlgebraicBundleCut.Ready Z.T k := ⟨n,old D Z.b,Z.basis.free,_,_,Z.basis.basis⟩
  exact (Z.model hk V).onto_basis B
include hk in
theorem same [IsDomain K] (w z : S.H k) : V.map D w = V.map D z ↔ Z.lift w = Z.lift z := by
  rw [← (Z.bijective hk V D).1.eq_iff,Z.value,Z.value]
  exact ⟨fun e => by rw [e],fun e => funext fun j => Model.embeds Z.ne (congrFun e j)⟩

omit [Algebra.Smooth ℂ K] in
theorem witness {w : S.H k} {z} (h : Witness D S w z) :
    Witness (old D Z.b) Z.T (Z.lift w) (fun i => Z.lift (z i)) :=
  localized D Z.u (Stack.witness A D h)

include Z hk in
theorem horizontal [IsDomain K] {w : S.H k} {z} (h : Witness D S w z) (i : Fin n) :
    error V D i w (z i) = 0 := by
  let b := Z.b
  let U := Z.model hk V
  let B := old D b
  have hv (v) : (V.tensor (Away b)).map B ((incl (Away b) S).coho k v) = U.map B (Z.lift v) :=
    (V.change D _ B v).trans (Z.value hk V D v).symm
  have he : error (V.tensor (Away b)) B i ((incl (Away b) S).coho k w) ((incl (Away b) S).coho k (z i)) = 0 := by
    unfold error
    rw [hv,hv,sub_eq_zero]
    exact (U.derivative B i (Z.lift w)).trans (congrArg (U.map B)
      (AlgebraicBundleWitness.derivative B Z.T (Z.T.smooth B) (Z.witness D h) i))
  funext j
  apply Model.embeds Z.ne
  exact (congrFun ((move_error V D b i w (z i)).symm.trans he) j).trans (map_zero _).symm
end Patch
end SharpPeriods.AlgebraicBundleHorizontal
