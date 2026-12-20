module

public import PeriodDeligneCone

@[expose] public section

/-! # Algebraic comparison of a marked Čech complex and a grid -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpack
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne DeligneGrid
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ} {K:Type} [CommRing K] [Algebra ℂ K]

abbrev Row (K:Type) [CommRing K] [Algebra ℂ K] (m:ℕ) := Rings K (shape m)
abbrev Double (K:Type) [CommRing K] [Algebra ℂ K] (m:ℕ) := Grid K G (shape m)

structure Unpack (S:Row K m) (T:Double K m) where
  f : ∀i (j:Index m),S.R (atNode i j) →ₐ[ℂ] (T.X i).R j
  empty : ∀i (j:Index m),¬Plain j → Subsingleton ((T.X i).R j)
  main : ∀(j l:Index m) (_:Plain l) (e:Edge j l),
    (f 0 l).comp (S.abs.map j l e)=((T.X 0).abs.map j l e).comp (f 0 j)
  mark : ∀(j l:Index m) (h:Plain l) (e:Edge j l),
    (f 1 l).comp (S.abs.map (raise j) (raise l) (upperEdge h e))=((T.X 1).abs.map j l e).comp (f 1 j)
  outer : ∀(j:Index m) (h:Plain j),
    (f 1 j).comp (S.abs.map j (raise j) (boundary h))=((T.f 0 1 edge).map j).comp (f 0 j)

namespace Unpack
variable {S:Row K m} {T:Double K m} (u:Unpack S T)
abbrev Complete := ∀i (j:Index m),Plain j → Bijective (u.f i j)
abbrev alg := fun i => (T.X i).abs.block
attribute [local instance] AlgebraicBundleRelative.scalar

def deRham : DeligneCone.Charts S.abs.block (alg (T:=T)) T.alg.map where
  map i j := SmoothDescent.pull (u.f i j)
  empty i j h := by
    have := u.empty i j h
    exact ⟨fun x y => funext fun _ => Subsingleton.elim _ _⟩
  main j l h e x := by
    funext k
    change DeRham.pull (u.f 0 l) k (DeRham.pull _ k (x k))=DeRham.pull _ k (DeRham.pull (u.f 0 j) k (x k))
    rw [←DeRham.pull_comp,←DeRham.pull_comp,u.main j l h e]
  mark j l h e x := by
    funext k
    change DeRham.pull (u.f 1 l) k (DeRham.pull _ k (x k))=DeRham.pull _ k (DeRham.pull (u.f 1 j) k (x k))
    rw [←DeRham.pull_comp,←DeRham.pull_comp,u.mark j l h e]
  outer j h x := by
    funext k
    change DeRham.pull (u.f 1 j) k (DeRham.pull _ k (x j k))=(T.arrow 0 1 edge).rel.f _ j k
    rw [T.absolute]
    change _=DeRham.pull _ k (DeRham.pull (u.f 0 j) k (x j k))
    rw [←DeRham.pull_comp,←DeRham.pull_comp,u.outer j h]

abbrev forms : Map S.absolute T.alg.total := u.deRham.total
theorem value (x i) (j:Index m) (n) :
    u.forms.f x i j n=DeRham.pull (u.f i j) n (x (atNode i j) n) := rfl

theorem bijective (h:u.Complete) : Bijective u.forms.f :=
  DeligneCone.verified.cone u.deRham (fun i j p => SmoothDescent.equivalent (AlgEquiv.ofBijective _ (h i j p)))
end Unpack

end SharpPeriods.DeligneUnpack


end

/-! ## Equivalence of degree and Hodge steps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpack
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne DeligneGrid
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ} {K:Type} [CommRing K] [Algebra ℂ K]

namespace Unpack
variable {S:Row K m} {T:Double K m} (u:Unpack S T)
attribute [local instance] AlgebraicBundleRelative.scalar

theorem grade : S.abs.grade.Preserves T.P.grade u.forms := by
  refine u.deRham.grade S.abs.split (fun i => (T.X i).abs.split) T.P T.a ?_ ?_
  · intro i j h k x
    let f := (SmoothDescent.pull (u.f i j)).f
    change f (Series.cut (Cech.level (atNode i j)) (k+G.level i) x)=Series.cut (Cech.level j) k (f x)
    rw [DeligneMarkedFaces.grade i h,DeligneCone.plus]
    exact Series.diagonal _ (fun _ _ n e => congrArg (DeRham.pull (u.f i j) n) e) _ k x
  intro i j h k e x
  change Series.cut (Cech.level (atNode i j)) k x=0
  rw [DeligneMarkedFaces.grade i h]
  exact DeligneCone.before _ _ _ e x

abbrev F (T:Double K m) := (DeligneShift.forms T.a T.F).total

theorem respects : (PureForms.filtration S.abs).Respects (F T) u.forms := by
  intro p x hx i j n hn
  rw [value,hx _ n hn,map_zero]

theorem reflects (h:u.Complete) (p:ℤ) (x:S.absolute.E) (t:u.forms.f x∈(F T).sub p) :
    x∈(PureForms.filtration S.abs).sub p := by
  intro j n e
  obtain ⟨⟨i,⟨l,a⟩⟩,rfl⟩ := (match' (m:=m)).2 j
  let z := PureSpan.pullIso (AlgEquiv.ofBijective (u.f i l) (h i l a)) n
  exact z.injective ((t i l n e).trans (map_zero z).symm)
end Unpack

end SharpPeriods.DeligneUnpack


end

/-! ## Transport of strictness and of the filtered cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpack
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne DeligneGrid
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ} {K:Type} [CommRing K] [Algebra ℂ K]

namespace Unpack
variable {S:Row K m} {T:Double K m} (u:Unpack S T) (h:u.Complete)

include h in
theorem strict (e:(F T).Strict) : (PureForms.filtration S.abs).Strict := by
  intro p k x hx hy
  have t := u.respects p hy
  change u.forms.f (S.absolute.d x)∈(F T).sub p at t
  rw [←u.forms.chain] at t
  obtain ⟨a,ha,r⟩ := e p k (u.forms.f x) ((u.grade k x).trans (congrArg u.forms.f hx)) t
  obtain ⟨y,rfl⟩ := (u.bijective h).2 a
  refine ⟨y,u.reflects h p y ha,(u.bijective h).1 ?_⟩
  exact (u.forms.chain y).symm.trans (r.trans (u.forms.chain x))

include h in
theorem filtered (k:ℕ) (p:ℤ) : (PureForms.F S.abs k p).map (u.grade.map k)=(F T).on k p := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr ((PureForms.filtration S.abs).respects u.grade u.respects k p)) ?_
  intro x hx
  obtain ⟨v,_,hv,r⟩ := ((F T).mem k p x).mp hx
  obtain ⟨a,ha⟩ := (u.bijective h).2 v.val
  have b : S.absolute.d a=0 := (u.bijective h).1 (by rw [map_zero,←u.forms.chain,ha];exact v.prop)
  let z:S.absolute.Z := ⟨a,b⟩
  have t : u.forms.z z=v := Subtype.ext ha
  refine ⟨S.abs.grade.at' k (S.absolute.cls z),⟨z,u.reflects h p _ (ha.symm ▸ hv),rfl⟩,?_⟩
  rw [u.grade.comm,u.forms.cls,t,r,T.P.grade.fixes]
end Unpack

end SharpPeriods.DeligneUnpack


end

/-! ## Restriction of ordinary and tame singular cochains to the two subdiagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpack
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne DeligneGrid
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ} {K:Type} [CommRing K] [Algebra ℂ K]

namespace Unpack
variable {S:Row K m} {T:Double K m} (u:Unpack S T)

open scoped AffineRings
include u in
theorem void (i) (j:Index m) (h:¬Plain j) : IsEmpty ((T.X i).space.X j) := by
  have := u.empty i j h
  constructor
  intro x
  exact zero_ne_one ((map_zero x).symm.trans ((congrArg x (Subsingleton.elim 0 1)).trans (map_one x)))

abbrev points (i) (j:Index m) := AlgebraicBundleSheet.pre (u.f i j)
def Keeps (X:Site S.space) (Y:T.Selection) :=
  ∀i (j:Index m) n σ,σ∈((Y.Y i).sets j).pick n → (u.points i j).comp σ∈(X.sets (atNode i j)).pick n
theorem ordinary : u.Keeps (full S.space) T.ordinary := fun _ _ _ _ _ _ => mem_univ _
theorem tame (E:S.Presentation) (P:T.Presentation) : u.Keeps (S.tame E) (T.tame P) :=
  fun i j _ _ e => ⟨fun _ => mem_univ _,SmoothDescent.tame_forward _ _ (u.f i j) e.2⟩

variable {X:Site S.space} {Y:T.Selection} (w:u.Keeps X Y)
abbrev terms (Y:T.Selection) := fun i => (Y.Y i).block (T.X i).square

def singular : DeligneCone.Charts (X.block S.square) (terms Y) Y.block.map where
  map i j := Cochains.pull (u.points i j) (w i j)
  empty i j h := by
    have := u.void i j h
    exact ⟨fun _ _ => funext fun n => funext fun σ => isEmptyElim (σ.val (Classical.arbitrary _))⟩
  main j l h e x := by
    funext n σ
    apply congrArg (x n)
    exact Subtype.ext (congrArg (fun a => (AlgebraicBundleSheet.pre a).comp σ.val) (u.main j l h e))
  mark j l h e x := by
    funext n σ
    apply congrArg (x n)
    exact Subtype.ext (congrArg (fun a => (AlgebraicBundleSheet.pre a).comp σ.val) (u.mark j l h e))
  outer j h x := by
    funext n σ
    apply congrArg (x j n)
    exact Subtype.ext (congrArg (fun a => (AlgebraicBundleSheet.pre a).comp σ.val) (u.outer j h))

abbrev cochains : Map (X.total S.square) Y.block.total := (u.singular w).total
theorem preserves : (X.grade S.square).Preserves Y.partition.grade (u.cochains w) := by
  refine (u.singular w).grade (X.split S.square) (fun i => (Y.Y i).split _) _ Y.shifted ?_ ?_
  · intro i j h k x
    let f := (Cochains.pull (u.points i j) (w i j)).f
    change f (Series.cut (Cech.level (atNode i j)) (k+G.level i) x)=Series.cut (Cech.level j) k (f x)
    rw [DeligneMarkedFaces.grade i h,DeligneCone.plus]
    exact Series.diagonal _ (fun _ _ _ e => funext fun _ => congrFun e _) _ k x
  intro i j h k e x
  change Series.cut (Cech.level (atNode i j)) k x=0
  rw [DeligneMarkedFaces.grade i h]
  exact DeligneCone.before _ _ _ e x
end Unpack

end SharpPeriods.DeligneUnpack


end

/-! ## Compatibility with integration of actual differential forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUnpack
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne DeligneGrid
open Cech (Index shape)
open DeligneMarkedFaces
open DeligneLine (G edge)
variable {m:ℕ} {K:Type} [CommRing K] [Algebra ℂ K]

namespace Unpack
variable {S:Row K m} {T:Double K m} (u:Unpack S T) (E:S.Presentation) (P:T.Presentation)
theorem integrates : Map.Commutes (S.integrate E).total (T.integrate P).total u.forms (u.cochains (u.tame E P)) := by
  intro x
  funext i j
  exact (AlgebraicBundleCompare.square (E (atNode (m:=m) i j)) (P i j)
    (u.f i j) (x (atNode (m:=m) i j))).symm
theorem restricts : Map.Commutes (S.restrict E).total (T.restrict P).total (u.cochains u.ordinary)
    (u.cochains (u.tame E P)) := fun _ => rfl

theorem through (k:ℕ) (x:S.abs.H k) :
    (DeligneGridMap.first P).map k (u.grade.map k x)=
      (DeligneGridMap.second P).map k ((u.preserves u.ordinary).map k (S.graded E k x)) := by
  have i := DeligneGridMap.square (u.integrates E P) (S.preserve E) (DeligneGridMap.first P)
    u.grade (u.preserves (u.tame E P)) k x
  have d := DeligneGridMap.square (u.restricts E P) ((S.tame E).preserve _) (DeligneGridMap.second P)
    (u.preserves u.ordinary) (u.preserves (u.tame E P)) k (S.graded E k x)
  rw [←i,←d]
  exact congrArg _ (Subtype.ext ((S.determines E x.val).symm))
end Unpack

structure Claims : Prop where
  filtered : ∀{m:ℕ}{K:Type} [CommRing K] [Algebra ℂ K] {S:Row K m} {T:Double K m} (u:Unpack S T),
    u.Complete → Bijective u.forms.f ∧ ((Unpack.F T).Strict → (PureForms.filtration S.abs).Strict) ∧
    ∀k p,(PureForms.F S.abs k p).map (u.grade.map k)=(Unpack.F T).on k p
  cochains : ∀{m:ℕ}{K:Type} [CommRing K] [Algebra ℂ K] {S:Row K m} {T:Double K m} (u:Unpack S T)
    (E:S.Presentation) (P:T.Presentation) (k:ℕ) (x:S.abs.H k),
    (DeligneGridMap.first P).map k (u.grade.map k x)=
      (DeligneGridMap.second P).map k ((u.preserves u.ordinary).map k (S.graded E k x))

theorem verified : Claims := ⟨fun u h => ⟨u.bijective h,u.strict h,u.filtered h⟩,@Unpack.through⟩

end SharpPeriods.DeligneUnpack
