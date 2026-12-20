module

public import PeriodDeligneFiberSystems

@[expose] public section

/-! # On a product the fixed-curve period rows compute the intrinsic scheme structures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrderedOpenCurves
open CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point along fiber inclusion fiberMap)
open DeligneMarked (Mark arrow)
open DeligneStrata (Structure)
open DeligneCurveDimension (Small curves)
open IntrinsicFibers (Product)
open PurePunctured (Compactification)
open DeligneRelativeCup (marks)
open DeligneSystems (Admissible)
open scoped Schemes Topology
variable {S T X Y : Space} [Smooth S.hom] (P:Pair S)

open DeligneFiberSystems (Curves system)
variable {L Z:Space} {p:L⟶S} (d:Product p X) (i:Z⟶L) (E:Compactification X)
    [LocallyOfFiniteType L.hom] [CompactSpace L.left] [IsClosedImmersion i.left]
    [T2Space (Point X)] {n:ℕ} (b:Fin n→(S⟶X)) (h:ProjectiveMotion.Distinct b) (v:d.Above i b)
local notation "G" => d.graph i b h v
local notation "A" => ProjectiveMotion.pair (X:=X) p i G 1
local notation "J" => ProjectiveMotion.labels (X:=X) p i G
local notation "iso" => ProjectiveMotion.first (X:=X) p i G
theorem geometric (C:Curves A) : DeligneOpenMarking.Intrinsic (P:=A) E J (@system S _ A C) := by
  intro x
  have := C
  have := DeligneFiberSystems.finite A x
  have := DeligneFiberSystems.compact A x
  have := DeligneFiberSystems.separated A x
  have:=E.finite
  have:=E.compact
  have:=E.domain
  have:=E.regular
  have:=DeligneCurveModels.separated E
  have c:=DeligneDimensionOne.smooth X
  let e:=d.fiberIso x
  have m:MapsTo (along e.hom) (marks A x) ((J).marked x) :=
    fun y t=>(d.incidence i b h v 1 x y).mp t
  have k: (J).fiber x=arrow e.hom m:=by
    rw [show (J).fiber x=_ from GraphProduct.compare p i G x]
    apply Cycles.Transport.pair_ext
    ext y
    exact d.match_point i b h v x y
  rw [k]
  have t:=DeligneCurves.maps (curves (DeligneDimensionBound.integral (.inl c)))
    (DeligneClosedSupports.finite ((J).finite x)) (curves (Curves.small (P:=A) x))
    (DeligneClosedSupports.immersion (fiberMap (A).p x (A).i)) e.hom m 1
  rw [DeligneCurves.integral _ _ c,(DeligneIntegralCurves.intrinsic _ _ _).smooth E,
    Compactification.relative,dite_eq_left ((J).finite x)] at t
  exact t

include E in
theorem ordered (C:Curves A) : Admissible (@system S _ A C) 0 3 := by
  have w:=DeligneOpenMarking.independent (P:=A) E J iso (@system S _ A C) (geometric d i E b h v C)
  exact w.symm ▸ DeligneMarkedOpenLimits.admissible (P:=A) E J b (fun _ _=>rfl) iso

end SharpPeriods.DeligneOrderedOpenCurves


end

/-! ## Finite étale labels descend over a connected smooth stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrderedOpenCurves
open CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point along fiber inclusion fiberMap)
open DeligneMarked (Mark arrow)
open DeligneStrata (Structure)
open DeligneCurveDimension (Small curves)
open IntrinsicFibers (Product)
open PurePunctured (Compactification)
open DeligneRelativeCup (marks)
open DeligneSystems (Admissible)
open scoped Schemes Topology
variable {S T X Y : Space} [Smooth S.hom] (P:Pair S)

open DeligneFiberSystems (Curves system)
variable {L Z:Space} {p:L⟶S} (d:Product p X) (i:Z⟶L) (E:Compactification X)
    [LocallyOfFiniteType L.hom] [CompactSpace L.left] [IsClosedImmersion i.left]
    [T2Space (Point X)] {n:ℕ} (b:Fin n→(S⟶X)) (h:ProjectiveMotion.Distinct b) (v:d.Above i b)
local notation "G" => d.graph i b h v
local notation "A" => ProjectiveMotion.pair (X:=X) p i G 1
local notation "J" => ProjectiveMotion.labels (X:=X) p i G
local notation "iso" => ProjectiveMotion.first (X:=X) p i G
theorem same {P Q:Pair S} [Curves P] [Curves Q] (e:P=Q) (v:Admissible (system Q) 0 3) : Admissible (system P) 0 3:=by
  cases e;exact v

variable [Curves P] (r : Product P.p X) (s : P.degree=1)
    [IsFinite (P.i ≫ P.p).left] [Etale (P.i ≫ P.p).left]
open MixedInverseImage (Stable change)
omit [IsFinite (P.i ≫ P.p).left] [Etale (P.i ≫ P.p).left] in
include r E s in
theorem upstairs (B:OrderedMarks.Splitting (P.i ≫ P.p) n)
    [Smooth B.T.hom] [LocallyOfFiniteType (Schemes.pull P.p B.g).hom] [CompactSpace (Schemes.pull P.p B.g).left] :
    ∃t:Stable P B.g,Admissible (system (change P B.g t)) 0 3 := by
  let f:=r.pull B.g
  let a:=IsotrivialCurves.b r P.i B
  have u:=IsotrivialCurves.distinct r P.i B
  have v:=IsotrivialCurves.incidence r P.i B
  let F:=f.graph _ a u v
  have t : Stable P B.g := (GraphProduct.invariant _ _ F).stable
  let Q:=change P B.g t
  let N:=ProjectiveMotion.pair (X:=X) _ _ F 1
  have e:Q=N:=by
    dsimp only [Q,N,change,ProjectiveMotion.pair,GraphProduct.pair]
    rw [s]
  have c:Curves N:=e ▸ (inferInstanceAs (Curves Q))
  have m:Admissible (system N) 0 3:=ordered f _ E a u v c
  exact ⟨t,same e m⟩

omit [Curves P] in
theorem connected [ConnectedSpace S.left] :
    ∃n,Function.Surjective (OrderedMarks.split (P.i ≫ P.p) n).g.left := by
  obtain ⟨x⟩:=(inferInstance : Nonempty S.left)
  obtain ⟨j,t⟩:=OrderedMarks.covers (P.i ≫ P.p) x
  let B:=OrderedMarks.split (P.i ≫ P.p) j
  have w:IsClopen (range B.g.left):=
    ⟨B.g.left.isClosedMap.isClosed_range,B.g.left.isOpenMap.isOpen_range⟩
  exact ⟨j,range_eq_univ.mp (w.eq_univ ⟨x,t⟩)⟩

include E r s in
theorem admissible [ConnectedSpace S.left] : Admissible (system P) 0 3 := by
  obtain ⟨j,t⟩:=connected P
  let B:=OrderedMarks.split (P.i ≫ P.p) j
  have:=IsotrivialCurves.smooth B.g
  have:=IsotrivialCurves.finite P B.g
  have:=IsotrivialCurves.compact P B.g
  obtain ⟨v,w⟩:=upstairs P E r s B
  exact DeligneFiberSystems.descent P B.g v t w

def Claims := ∀{S X:Space} [Smooth S.hom] (P:Pair S) [Curves P] (_:Compactification X)
    (_:Product P.p X) [IsFinite (P.i≫P.p).left] [Etale (P.i≫P.p).left] [ConnectedSpace S.left],
    P.degree=1 → Admissible (system P) 0 3
theorem verified : Claims := by
  intro S X _ P _ E r _ _ _ s
  have:=DeligneCurveModels.separated E
  have:=DeligneModification.hausdorff X
  exact admissible P E r s

end SharpPeriods.DeligneOrderedOpenCurves
