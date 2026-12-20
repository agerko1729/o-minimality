module

public import PeriodPureInclusions.Forgetting

@[expose] public section

/-! # Products for disjoint graphs of punctures and endpoints -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureInclusions
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
open PureGraphCurves (Open motion missing)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
variable {X Y Z:Space} {n m:ℕ} (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))

def labels:PureMoving.Labels (Point S) (SpaceOf X) (Fin n ⊕Fin m):=Sum.elim (motion b) (motion c)
def Distinct:=∀p,Injective (fun i=>labels b c i p)

theorem left (s:Point S):zone (labels b c) (range Sum.inl) s=missing b s:=by
  rw [zone,←range_comp,missing,zone,image_univ]
  rfl
theorem right (s:Point S):zone (labels b c) (range Sum.inr) s=missing c s:=by
  rw [zone,←range_comp,missing,zone,image_univ]
  rfl
theorem same:surface (motion b) univ=surface (labels b c) (range Sum.inl):=by
  ext z
  change z.2∉missing b z.1↔z.2∉zone (labels b c) _ _
  rw [left]

variable {b} (D:Open b Y)(i:Z⟶Y)
def Incidence:=∀y,y∈range (along i) ↔along D.f y∈missing c (along D.p y)

variable [Smooth S.hom][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable (v:Distinct b c)(t:Incidence c D i)
def presentation:PureGraphBundle.Presentation (family D.p i).bundle (labels b c) (range Sum.inl) (range Sum.inr) where
  e:=D.points.trans (Homeomorph.setCongr (same b c))
  first s w:=D.presentation.first s w
  second s w h:=by
    change along D.p w=s at h
    change w∈range (along i) ↔ (D.chart w).2∈zone (labels b c) (range Sum.inr) s
    rw [D.second,right,←h]
    exact t w

include v t in
theorem trivial:(family D.p i).Trivializes:=
  PureGraphBundle.trivial (PureFamilies.atlas X) v _ (presentation c D i t)

end SharpPeriods.PureInclusions
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureInclusions
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
open PureGraphCurves (Open motion missing)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
variable {X Y Z:Space} {n m:ℕ} (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))
variable {b} (D:Open b Y)(i:Z⟶Y)
variable [Smooth S.hom][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable (v:Distinct b c)(t:Incidence c D i)
variable [CompactSpace S.left][IsClosedImmersion i.left]

abbrev data (k:ℕ):Pair S:=
  letI:=D.finite
  letI:=D.compact
  PureUnordered.pair D.p i (trivial c D i v t) k

theorem above (s:Point S)(k:ℕ):
    marks (data c D i v t k) s=along (D.fiberMap s) ⁻¹' missing c s:=by
  ext y
  change y∈range (along (Schemes.fiberMap D.p s i)) ↔ along (D.fiberMap s) y∈missing c s
  have e:along D.p (along (Schemes.inclusion D.p s) y)=s:=(Schemes.fiber_range D.p s).le (mem_range_self y)
  rw [Schemes.fiber_mem,t _,e,Open.fiberMap,Schemes.along_comp]
  rfl

theorem finite (s:Point S)(k:ℕ):(marks (data c D i v t k) s).Finite:=by
  rw [above]
  have h:(missing c s).Finite:=finite_univ.image _
  exact h.preimage (Schemes.along_inj _).injOn

theorem alone (s:Point S)(k:ℕ)(r:m≤1):(marks (data c D i v t k) s).Subsingleton:=by
  rw [above]
  intro y a z b
  obtain ⟨u,_,h⟩:=a
  obtain ⟨w,_,g⟩:=b
  have e:u=w:=Fin.ext (by have:=u.isLt;have:=w.isLt;omega)
  subst w
  exact Schemes.along_inj (D.fiberMap s) (h.symm.trans g)

theorem result (k:ℕ)(r:k=1→m≤1):Absolute (data c D i v t k):=by
  have:=D.finite
  have:=D.compact
  have a:ProjectiveMotion.Distinct b:=fun s i j h=>Sum.inl.inj (v s (a₁:=.inl i) (a₂:=.inl j) h)
  exact ready _ (PureUnordered.ordered _ a D rfl) (fun s=>⟨finite c D i v t s k,fun e=>alone c D i v t s k (r e)⟩)

end SharpPeriods.PureInclusions
