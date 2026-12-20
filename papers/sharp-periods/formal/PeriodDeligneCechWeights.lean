module

public import PeriodDeligneRelative
public import PeriodDeligneIntrinsic

@[expose] public section

/-! # Weight on the relative Čech complex of a closed pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCechWeights
open DeligneMarkedFaces DeligneRelative DeligneUnpack
open DeligneLine (G)
open Cech (Index shape)
variable {m:ℕ}
abbrev row (j:Index m) : ℕ := if Plain j then 0 else 1
theorem level (i:G.Node) {j:Index m} (t:Plain j) : row (atNode i j)=G.level i := by
  fin_cases i
  · exact ite_eq_left t
  exact ite_eq_right (marked j)
def levels (m:ℕ) : Levels (shape m) where
  row := row (m:=m)
  order i j e := by
    by_cases t:Plain (m:=m) j
    · rw [row,row,ite_eq_left t,ite_eq_left (before t e)]
    unfold row
    rw [ite_eq_right t]
    split <;> omega
  bound i := by
    obtain ⟨⟨l,⟨j,h⟩⟩,rfl⟩ := (match' (m:=m)).2 i
    change row (atNode l j)≤Cech.level (atNode l j)
    rw [level l h,DeligneMarkedFaces.grade l h]
    omega

variable {K:Type} [CommRing K] [Algebra ℂ K] {S:Row K m} {T:Double K m}
    (u:Unpack S T) (h:u.Complete) (k:ℕ) (n:ℤ)
abbrev columns (T:Double K m) (k:ℕ) (n:ℤ) :=
  (DeligneColumns.columns T.P).total.W (DeligneShift.step k n G)
include h in
theorem preserves (v:S.absolute.E) : u.forms.f v∈(columns T k n).v ↔ v∈allowed S.abs (levels m) (k-n) := by
  rw [columns,DeligneShift.support]
  constructor
  · intro e l d g
    obtain ⟨⟨i,⟨j,t⟩⟩,rfl⟩ := (match' (m:=m)).2 l
    change (row (atNode (m:=m) i j):ℤ)<k-n at g
    rw [level i t] at g
    let z := PureSpan.pullIso (AlgEquiv.ofBijective (u.f i j) (h i j t)) d
    exact z.injective ((congrFun (congrFun (e i (by omega)) j) d).trans (map_zero z).symm)
  intro e i hi
  funext j d
  by_cases t:Plain (m:=m) j
  · have a : (row (atNode (m:=m) i j):ℤ)<k-n := by rw [level i t];omega
    rw [u.value,e _ _ a,map_zero];rfl
  have := u.empty i j t
  exact Subsingleton.elim _ _

end SharpPeriods.DeligneCechWeights


end

/-! ## Comparison on cocycles of bounded weight -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCechWeights
open DeligneMarkedFaces DeligneRelative DeligneUnpack
open DeligneLine (G)
open Cech (Index shape)
variable {m:ℕ}
variable {K:Type} [CommRing K] [Algebra ℂ K] {S:Row K m} {T:Double K m}
    (u:Unpack S T) (h:u.Complete) (k:ℕ) (n:ℤ)
include h in
theorem filtered : (W S.abs (levels m) k n).map (u.grade.map k)=(columns T k n).on k := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,w,r⟩ := ((filtration S.abs (levels m)).mem k _ x).mp hx
    refine ((columns T k n).member k _).mpr
       ⟨u.forms.z z,(u.grade k z.val).trans (congrArg u.forms.f hz),(preserves u h k n z.val).mpr w,?_⟩
    rw [←u.forms.cls,r];rfl
  intro x hx
  obtain ⟨v,_,hv,r⟩ := ((columns T k n).member k x).mp hx
  obtain ⟨a,ha⟩ := (u.bijective h).2 v.val
  have b : S.absolute.d a=0 := (u.bijective h).1 (by rw [map_zero,←u.forms.chain,ha];exact v.prop)
  let z:S.absolute.Z := ⟨a,b⟩
  have t : u.forms.z z=v := Subtype.ext ha
  refine ⟨S.abs.grade.at' k (S.absolute.cls z),⟨z,(preserves u h k n a).mp (ha.symm ▸ hv),rfl⟩,?_⟩
  rw [u.grade.comm,u.forms.cls,t,r,T.P.grade.fixes]

open CategoryTheory DeligneComparison DeligneGrid
open scoped AffineRings
variable {D:Diagram.System G} (A:Model T D) (c:D.Cancel) {X:TopCat.{0}} {M:Set X}
    {f:∀i,C(S.space.X i,X)} {g:∀i,C(D.X i,X)}
    (a:Hyperdescent.Pair.Resolves S.space M f k) (b:Hyperdescent.Pair.Resolves D M g k)
    (t:DeligneComparison.Compatible u A f g) (E:S.Presentation) (P:T.Presentation) (w:T.Smooth)
include h t in
theorem agrees : (W S.abs (levels m) k n).map (left a E)=
    ((columns T k n).on k).map (right A c b P w).toLinearMap := by
  rw [←filtered u h k n,←Submodule.map_comp]
  exact congrArg (fun q => (W S.abs (levels m) k n).map q)
    (LinearMap.ext (fun x => (DeligneComparison.agrees u A c a b t E P w x).symm))

end SharpPeriods.DeligneCechWeights


end

/-! ## Weights computed by the intrinsic relative diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCechWeights
open DeligneMarkedFaces DeligneRelative DeligneUnpack
open DeligneLine (G)
open Cech (Index shape)
variable {m:ℕ}
open CategoryTheory AlgebraicGeometry Topology Schemes
open DeligneTerms DelignePairs DeligneIntrinsic
open scoped Schemes AffineRings
variable {X Y:Space} {i:Y⟶X} {L:(objects i).Layout m}

theorem route {U:Double ℂ m} {D:Diagram.System G} {Z:TopCat.{0}} {V:Set Z} {k:ℕ}
    (O:DeligneGrid.Model U D) (c:D.Cancel) {g:∀i,C(D.X i,Z)}
    (z:Hyperdescent.Pair.Resolves D V g k) [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair V) k)]
    (E:U.Presentation) (w:U.Smooth) [DeligneGrid.Model.Finite D]
    (s:O.Criteria E) (p:ℤ) :
    (((O.resolution E w c (DeligneCech.defined m) (DeligneRational.shape 1) s).pair z).structure').W p=
      ((columns U k p).on k).map (DeligneComparison.right O c z E w).toLinearMap := rfl

variable [Pure X] [Pure Y] [IsClosedImmersion i.left]
attribute [local instance] DelignePairs.pure DelignePairs.finite DelignePairs.smooth
variable {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering (map X)).cochains)
set_option maxHeartbeats 800000 in
theorem periods (k:ℕ) (n:ℤ) : (DelignePairs.mixed i k).W n=
    (W (DeligneCech.S R (map X)).abs (levels m) k n).map (DeligneCech.period R (map X) (V:=condition i) rfl E k) := by
  obtain ⟨L,e,h⟩ := exact_cover i C
  subst C
  let A := DeligneTerms.regions L
  let P := reference A
  rw [DelignePairs.computes i k A P]
  have ht := agrees (unpack R A e) (complete R A e) k n (model A (cancel i)) (cancel i).system
    (DeligneCech.resolves (DeligneCech.atlas R (map X) (V:=condition i) rfl) k) (DelignePairs.resolves i k)
    (compatible R A e) (DeligneCech.frames R (map X) E) (frames A (cancel i) P) (DeligneTerms.smooth A (cancel i))
  have := DeligneTerms.finite (objects i)
  exact (route (model A (cancel i)) (cancel i).system (DelignePairs.resolves i k)
    (frames A (cancel i) P) (DeligneTerms.smooth A (cancel i)) (DeligneTerms.criteria A (cancel i) P) n).trans ht.symm

structure Claims : Prop where
  periods : ∀{X Y:Space} {i:Y⟶X} [Pure X] [Pure Y] [IsClosedImmersion i.left]
    {m:ℕ}{C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering (map X)).cochains)
    (k:ℕ) (n:ℤ), (DelignePairs.mixed i k).W n=
    (W (DeligneCech.S R (map X)).abs (levels m) k n).map (DeligneCech.period R (map X) (V:=condition i) rfl E k)
theorem verified : Claims := ⟨fun {_ _ _} _ _ _ {_ _} R E => periods R E⟩

end SharpPeriods.DeligneCechWeights
