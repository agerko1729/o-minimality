module

public import PeriodAlgebraicBundleAxial

@[expose] public section

/-! # Scalar action on the integration pairings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundlePeriod
variable [Algebra.FiniteType ℂ K] (x : Pt K)
theorem scales (a : K) (v : S.H k) (b : Cycle S k x) :
    period S E x k (restricted S k a v) b = x a * period S E x k v b := by
  let _ := Localization.action x
  have := Localization.tower x
  let T := tensor ℂ S
  let u : Morphism x S T := incl ℂ S
  let G := presentation S ℂ E
  have hc : u.Cartesian := cartesian ℂ S
  let z := AlgHom.id ℂ ℂ
  have e : pre x z = x := AlgHom.id_comp x
  have h (c) : u.coho k (restricted S k a c) = x a • u.coho k c := by
    refine ((u.graded k) a c).trans ?_
    exact DFunLike.congr_fun ((restricted T k).commutes (x a)) _
  have he (c : Cycle T k z) : period S E (pre x z) k (restricted S k a v) ((u.fiber z).betti k c) =
      x a * period S E (pre x z) k v ((u.fiber z).betti k c) := by
    rw [← natural S E G u,← natural S E G u,h,map_smul]
    rfl
  have hv : ∀b, period S E (pre x z) k (restricted S k a v) b = x a * period S E (pre x z) k v b := by
    intro c;obtain ⟨d,rfl⟩ := ((hc.fiber z).betti k).2 c;exact he d
  rw [e] at hv
  exact hv b
end SharpPeriods.AlgebraicBundleCoherent


end

/-! ## The map from relative classes to regular section coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]

structure Model (k : ℕ) where
  E : S.Presentation
  paths : AlgebraicBundleAxial.Paths S k
  X : Schemes.Space
  [smooth : Smooth X.hom]
  M : X.left.Modules
  [free : SheafOfModules.IsLocallyFree M]
  [finite : SheafOfModules.IsFiniteType M]
  F : Connection M
  regular : RegularSingular F
  C : Chart M
  q : C.ring →ₐ[ℂ] K
  H : Bond C F q S k univ
attribute [instance] Model.smooth Model.free Model.finite

namespace Model
variable {S} (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
abbrev size := V.C.r
abbrev flat := ArithmeticPullback.connection V.C V.q V.F
abbrev scalar (w : S.H k) := AlgebraicBundleApproach.coefficients S V.E V.H.row w

include D in
theorem extend (w : S.H k) : ∃!a,Represents S V.E V.H.row w a :=
  AlgebraicBundleAxial.extend S V.E V.H.row w D V.H.behaves V.paths
    (V.H.dense V.regular D V.E w (AlgebraicBundleClasses.eligible S w))

def section_ (w : S.H k) : Fin V.size → K :=
  (V.extend D w).choose
theorem represents (w : S.H k) : Represents S V.E V.H.row w (V.section_ D w) :=
  (V.extend D w).choose_spec.1
theorem coord (w : S.H k) (x : Pt K) (i : Fin V.size) : x (V.section_ D w i) = V.scalar w x i :=
  ((criterion S V.E V.H.row w _).mp (V.represents D w) x i).symm
theorem scale (b : K) (w : S.H k) : V.section_ D (restricted S k b w)=b • V.section_ D w := by
  funext i
  apply RationalSections.coordinate_ext (AffineArithmetic.coordinates D)
  intro x
  change x (V.section_ D (restricted S k b w) i) = x (b * V.section_ D w i)
  rw [map_mul,V.coord,V.coord]
  exact scales S V.E x b w _
def map : S.H k →ₗ[ℂ] (Fin V.size → K) where
  toFun := V.section_ D
  map_add' u v := by
    funext i
    apply RationalSections.coordinate_ext (AffineArithmetic.coordinates D)
    intro x
    rw [Pi.add_apply,map_add,V.coord,V.coord,V.coord]
    unfold scalar AlgebraicBundleApproach.coefficients
    rw [map_add,LinearMap.add_apply]
  map_smul' a v := by
    change V.section_ D (a • v) = a • V.section_ D v
    have h := V.scale D (algebraMap ℂ K a) v
    rw [AlgHom.commutes,algebraMap_smul] at h
    exact h
end Model
end SharpPeriods.AlgebraicBundleCoherent


end

/-! ## Functoriality under Cartesian base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
namespace Model
variable {S} (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
variable {L : Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] {T : Rings L G} {a : K →ₐ[ℂ] L}
    {u : AlgebraicBundleBase.Morphism a S T} (h : u.Cartesian) (J : T.Presentation)

omit [Algebra.Smooth ℂ L] [Algebra.Smooth ℂ K] in
include h in
theorem move (l : ℕ) (hs : ∀p:C(AlgebraicBundleTruncation.Time,Pt K), AlgebraicBundleAxial.Bound S p l)
    (p : C(AlgebraicBundleTruncation.Time,Pt L)) : AlgebraicBundleAxial.Bound T p l := by
  let v := (pre a).comp p
  let f := S.bundle.includeAt v (S.joint _) 0 rfl
  let g := T.bundle.includeAt p (T.joint _) 0 rfl
  open AlgebraicBundleCech.Move in
  apply (classes g l).mp
  apply (square _ _ (Equiv.ofBijective _ ((h.fiber (p 0)).classes l))
    (Equiv.ofBijective _ ((h.family p p.continuous).classes l)) ?_).mpr ((classes f l).mpr (hs v))
  intro b
  change (u.family p).classes l (g.classes l b) = f.classes l ((u.fiber _).classes l b)
  rw [← Diagram.System.Morphism.classes_comp,← Diagram.System.Morphism.classes_comp]
  rfl

omit [Algebra.Smooth ℂ L] [Algebra.Smooth ℂ K] in
include h in
theorem surjects (hs : Surjects S) : Surjects T := fun p l => move h l (fun x => hs x l) p

omit [Algebra.Smooth ℂ L] [Algebra.Smooth ℂ K] in
include h in
theorem carry (hs : AlgebraicBundleAxial.Paths S k) : AlgebraicBundleAxial.Paths T k := move h (k+1) hs

abbrev pull : Model T k where
  E := J
  paths := carry h V.paths
  X := V.X
  M := V.M
  F := V.F
  regular := V.regular
  C := V.C
  q := a.comp V.q
  H := V.H.pull h (mapsTo_univ _ _)
theorem natural {m} (B : Coframe.Coordinates ℂ L (Fin m)) (w : S.H k) :
    (V.pull h J).map B (u.coho k w) = a ∘ V.map D w := by
  funext i
  apply RationalSections.coordinate_ext (AffineArithmetic.coordinates B)
  intro x
  change x ((V.pull h J).section_ B _ i) = (pre a x) (V.section_ D w i)
  rw [coord,coord]
  exact V.H.pull_value V.E w h (mapsTo_univ _ _) J x i

variable (L) [Algebra K L] [IsScalarTower ℂ K L]
abbrev tensor := V.pull (cartesian L S) (presentation S L V.E)
theorem change {m} (B : Coframe.Coordinates ℂ L (Fin m)) (w : S.H k) :
    (V.tensor L).map B ((incl L S).coho k w) = (algebraMap K L) ∘ V.map D w :=
  V.natural D _ _ B w
end Model
end SharpPeriods.AlgebraicBundleCoherent
