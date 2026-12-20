module

public import PeriodDeligneReducedSystems

@[expose] public section

/-! # The singular mixed structure does not require smoothness of the marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneReducedModification
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)

omit [Algebra.FiniteType ℂ K]
include T in
theorem eligible (h:ClassicalFibers B.p) : Eligible B where
  standard := h
  finite x := (T.u.marking x T.equal).symm ▸ DeligneExceptional.preimage (T.u.point x) (T.finite x)

variable [Eligible B] (x:Character K)
def model : Model (A.top x) where
  Y:= B.top x
  f:= T.u.point x
  small:= inferInstanceAs (IsFinite (T.u.fiber (specMap x)).left)
  E:= T.J.mark x
  fin:=T.finite x
  outside:=T.u.outside x T.unique
def large : (model T x).Large (A.mark x) :=
  ⟨_,T.finite x,inside A T.j T.larger x,Subset.rfl⟩

variable [IsSeparated A.p.left]
def middle (k:ℕ) : T.J.MixedAt k := fun x => (large T x).totalSpace k
def mixed (k:ℕ) : A.MixedAt k := fun x => (large T x).result k
theorem agrees [PureAt B.p B.i] (k:ℕ) : mixed T k=T.mixed k := rfl
variable {C:Family K} [Eligible C] (U:Presentation A C)
theorem independent (r:∀x,∃z:C.top x⟶B.top x,z≫T.u.point x=U.u.point x) (k:ℕ) : mixed T k=mixed U k := by
  funext y
  obtain ⟨z,hz⟩ := r y
  exact DeligneExceptionalMaps.independent (large T y) (large U y) z hz k

omit [IsSeparated A.p.left] in
theorem bigger (k:ℕ) : field k T.insert.arrow x=(large T x).push k :=
  congrArg (RelativeBetti.pull k) (enlarged A T.j T.larger x)
theorem projects (k:ℕ) : Maps k T.insert.arrow (middle T k) (mixed T k) := by
  intro y
  rw [bigger]
  exact (large T y).projects k
theorem onto {k:ℕ} (h:0<k) : Surjective (field k T.insert.arrow x) := by
  rw [bigger]
  exact DeligneExceptional.onto (large T x).total (large T x).larger h

theorem fiber (k:ℕ) : Bijective (field k T.u.arrow x) ∧
    (middle T k x).Maps (DeligneMarkedModel.mixed B k x) (field k T.u.arrow x) := by
  rw [field,Map.computes]
  exact DeligneFamilyModel.source (large T x) (N:=B.mark x) (T.u.marking x T.equal)
    (Eligible.finite (A:=B) x) (T.u.mapped (specMap x)) k

end SharpPeriods.DeligneReducedModification


end

/-! ## Boundary and transversality pass to the actual singular scheme pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneReducedModification
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)

open DeligneSubquotient (Has Both)
variable [Eligible B] [IsSeparated A.p.left]
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left))
    (q:T.J.supports (range g.left))

abbrev result (k:ℕ) := A.mixed g h k (mixed T k)
theorem zero : Both (result T g h 0) 0 1 := by
  apply DeligneDegreeZero.arbitrary _ rfl
  · intro x
    exact DeligneExceptional.automatic (A.backwards g h 0 _ x) (A.transfer g 0 x).symm.injective
      ((large T _).ready 0)
  intro x
  have a := (DeligneTransport.reflects _ (A.transfer g 0 x).symm.injective (A.backwards g h 0 (mixed T 0) x) 0).1
  have e : (mixed T 0 (DeligneRealizations.original g x)).W 0=⊤ :=
    ((DeligneCurveDegrees.step ((large T (DeligneRealizations.original g x)).full 0) 0).2.trans (ite_eq_right (by decide)))
  erw [e,Submodule.comap_top] at a
  exact a.symm

include q in
theorem transfer {k:ℕ} (e:0<k) {a d l} (s:Result g B k v (DeligneMarkedModel.mixed B k) a d l) :
    Result g A k h (mixed T k) a d l := by
  have b := sub g v q k T.u.arrow (fun x => (fiber T x k).2) (fun x => (fiber T x k).1.1) s
  exact quotient g h q k T.insert.arrow (projects T k) (fun x => onto T x e) b

structure Conclusion (k:ℕ) : Prop where
  first : 1≤k → Has (result T g h 1) 0 2
  boundary : Both (DeligneMarkedModel.structureOn B g v 1) 0 2 → Both (result T g h 1) 0 2
  other : ∀n≤k,n≠1 → Both (result T g h n) n 1
include q in
theorem apply (k:ℕ) (a:DeligneReducedSystems.Conclusion B g v k) : Conclusion T g h v k where
  first u := transfer T g h v q (a:=false) (k:=1) (d:=0) (l:=2) (by decide) (a.first u)
  boundary u := transfer T g h v q (a:=true) (k:=1) (d:=0) (l:=2) (by decide) u
  other n u s := by
    rcases n with _|n
    · exact zero T g h
    exact transfer T g h v q (a:=true) (k:=n+1) (d:=n+1) (l:=1) (Nat.succ_pos _) (a.other _ u s)

end SharpPeriods.DeligneReducedModification


end

/-! ## Arbitrary finite simultaneous modifications with standard projective fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneReducedModification
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneFamilyMap DeligneArrows
open DeligneFamilies (PureAt)
open DeligneExceptional (Model)
open DeligneTerms (Pure)
variable (A B:Family K)


open DeligneFamilyModel (Presentation)
open DeligneMarkedModel (Eligible)
open DeligneProjectiveCurves (ClassicalFibers)
variable {A B} (T:Presentation A B)

open DeligneMarkedReduction (Data)
open DeligneReducedSystems (OverSite)
variable [IsSeparated A.p.left] (k:ℕ)
def Piecewise [Eligible B] (P:Piece (affine K)) :=
  ∃(V:Site (affine K)) (D:Data V.enter B) (b:V.R) (d:b≠0)
    (_:Algebra.IsStandardSmooth ℂ (Away b)) (hs:Smooth (affine (Away b)).hom)
    (u:B.supports (V.shrink b d).support) (v:(DeligneMarkedArrows.model D).supports (range (principal b).left))
    (h:A.supports (V.shrink b d).support),
    @Site.piece _ (V.shrink b d) hs=P ∧ T.J.supports (V.shrink b d).support ∧
      OverSite B k V D b d u v ∧ Conclusion T (principal b≫V.enter) h u k
def Stratified [Eligible B] := ∃D:Partition (affine K) univ,∀V∈D.pieces,Piecewise T k V
def Solved := ∃c:Eligible B,@Stratified _ _ _ _ _ _ T _ k c

variable [IsSeparated B.p.left]
theorem partition [Eligible B] [Smooth B.p.left] : Stratified T k := by
  have w := (selectable A.p A.i).both (selectable T.J.p T.J.i)
  obtain ⟨D,r⟩ := (DeligneReducedSystems.generic B k).partition (selectable B.p B.i) ⊤ w
  refine ⟨D,fun U t => ?_⟩
  obtain ⟨⟨V,R,b,d,a,s,u,v,rfl,Q⟩,_,h,q⟩ := r U t
  exact ⟨V,R,b,d,a,s,u,v,h,rfl,q,Q,apply T (principal b≫V.enter) h u q k Q.2.1⟩
theorem geometric [Smooth B.p.left] (r:ClassicalFibers B.p) : Solved T k := by
  have b := eligible T r
  exact ⟨b,partition T k⟩
theorem curves [SmoothOfRelativeDimension 1 B.p.left] (s:DeligneProjectiveCurves.Curves B.p) : Solved T k := by
  have := SmoothOfRelativeDimension.smooth 1 B.p.left
  exact geometric T k (DeligneProjectiveCurves.family B.p s)

structure Claims : Prop where
  geometric : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B:Family K} (T:Presentation A B) [IsSeparated A.p.left] (k:ℕ)
    [IsSeparated B.p.left] [Smooth B.p.left], ClassicalFibers B.p → Solved T k
  curves : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B:Family K} (T:Presentation A B) [IsSeparated A.p.left] (k:ℕ)
    [IsSeparated B.p.left] [SmoothOfRelativeDimension 1 B.p.left], DeligneProjectiveCurves.Curves B.p → Solved T k
  independent : ∀{K:Type} [CommRing K] [Algebra ℂ K] {A B:Family K}
    (T:Presentation A B) [Eligible B] [IsSeparated A.p.left] {C:Family K} [Eligible C] (U:Presentation A C),
      (∀x,∃z:C.top x⟶B.top x,z≫T.u.point x=U.u.point x) → ∀k,mixed T k=mixed U k
theorem verified : Claims := ⟨@geometric,@curves,@independent⟩

end SharpPeriods.DeligneReducedModification
