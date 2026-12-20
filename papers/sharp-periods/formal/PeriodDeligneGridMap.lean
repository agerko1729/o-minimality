module

public import PeriodDeligneGrid
public import PeriodDeligneSubdiagram

@[expose] public section

/-! # Pullback of a grid of affine schemes along compatible maps on both diagram shapes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGridMap
open Deligne DeligneComplex DeligneDiagram DeligneShift DeligneGrid DeligneSubdiagram
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open scoped AffineRings
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H' : Diagram.Shape}

theorem shiftGrade {r:Faces G' G} {A:Block G} {B:Block G'} (g:Maps r A B)
    {P:Partition A} {Q:Partition B} {X:Nodes A} {Y:Nodes B}
    (p:Shifted X P) (q:Shifted Y Q) (t:∀i,(X (r.node i)).Preserves (Y i) (g.map i)) :
    P.grade.Preserves Q.grade g.total := by
  refine g.grade P Q fun i => ?_
  have v := p (r.node i)
  rw [r.level] at v
  exact v.respect (q i) (t i)

structure Link (S:Grid K G H) (T:Grid L G' H') (p:Faces G' G) (q:Faces H' H) where
  f : ∀i l,(S.X (p.node i)).R (q.node l) →ₐ[ℂ] (T.X i).R l
  outer : ∀i j e l,(f j l).comp ((S.f _ _ (p.edge i j e)).map (q.node l))=
    ((T.f i j e).map l).comp (f i l)
  inner : ∀i l m e,(f i m).comp ((S.X (p.node i)).abs.map _ _ (q.edge l m e))=
    ((T.X i).abs.map l m e).comp (f i l)

namespace Link
variable {S:Grid K G H} {T:Grid L G' H'} {p:Faces G' G} {q:Faces H' H} (u:Link S T p q)
attribute [local instance] AlgebraicBundleRelative.scalar

abbrev formsAt (i) : Maps q (S.X (p.node i)).abs.block (T.X i).abs.block where
  map l := SmoothDescent.pull (u.f i l)
  comm l m e x := by
    funext k
    change DeRham.pull (u.f i m) k (DeRham.pull _ k (x k))=
      DeRham.pull _ k (DeRham.pull (u.f i l) k (x k))
    rw [←DeRham.pull_comp,←DeRham.pull_comp,u.inner]

abbrev alg : Maps p S.alg T.alg where
  map i := (u.formsAt i).total
  comm i j e x := by
    funext l k
    change DeRham.pull (u.f j l) k ((S.arrow _ _ (p.edge i j e)).rel.f x (q.node l) k)=
      (T.arrow i j e).rel.f ((u.formsAt i).total.f x) l k
    rw [S.absolute,T.absolute]
    change _=DeRham.pull _ k (DeRham.pull (u.f i l) k (x (q.node l) k))
    rw [←DeRham.pull_comp,←DeRham.pull_comp,u.outer]

theorem grade : S.P.grade.Preserves T.P.grade u.alg.total := by
  refine shiftGrade u.alg S.a T.a fun i => (u.formsAt i).grade _ _ fun l k x => ?_
  let f := (SmoothDescent.pull (u.f i l)).f
  change Series.cut (H'.level l) k (f x)=f (Series.cut (H.level (q.node l)) k x)
  rw [q.level]
  exact (Series.diagonal _ (fun _ _ n h => congrArg (DeRham.pull (u.f i l) n) h) _ k x).symm

theorem filtration : (forms S.a S.F).total.Respects (forms T.a T.F).total u.alg.total := by
  intro a x hx i l n hn
  change DeRham.pull (u.f i l) n (x (p.node i) (q.node l) n)=0
  rw [hx _ _ n hn,map_zero]
end Link

end SharpPeriods.DeligneGridMap


end

/-! ## Pulling back ordinary and tame cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGridMap
open Deligne DeligneComplex DeligneDiagram DeligneShift DeligneGrid DeligneSubdiagram
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open scoped AffineRings
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H' : Diagram.Shape}

structure Move (p:Faces G' G) (D:Diagram.System G) (V:Diagram.System G') where
  g : ∀i,C(V.X i,D.X (p.node i))
  comm : ∀i j e,(D.map _ _ (p.edge i j e)).comp (g j)=(g i).comp (V.map i j e)

namespace Move
variable {p:Faces G' G} {D:Diagram.System G} {V:Diagram.System G'} (u:Move p D V)
    (h:D.Cancel) (w:V.Cancel)
def Keeps (X:Site D) (Y:Site V) := ∀i n σ,σ∈(Y.sets i).pick n → (u.g i).comp σ∈(X.sets (p.node i)).pick n
variable {X:Site D} {Y:Site V} (t:u.Keeps X Y)
abbrev maps : Maps p (X.block h) (Y.block w) where
  map i := Cochains.pull (u.g i) (t i)
  comm i j e x := by
    funext n σ
    apply congrArg (x n)
    exact Subtype.ext (congrArg (fun f => f.comp σ.val) (u.comm i j e))

theorem preserves : (X.grade h).Preserves (Y.grade w) (u.maps h w t).total := by
  refine (u.maps h w t).grade _ _ fun i k x => ?_
  let f := (Cochains.pull (u.g i) (t i)).f
  change Series.cut (G'.level i) k (f x)=f (Series.cut (G.level (p.node i)) k x)
  rw [p.level]
  exact (Series.diagonal _ (fun _ _ _ e => funext fun _ => congrFun e _) _ k x).symm

theorem carries : u.Keeps (full D) (full V) := fun _ _ _ _ _ => mem_univ _
abbrev cochains := u.maps h w u.carries
theorem grade : (Evaluation.P D h).Preserves (Evaluation.P V w) (u.cochains h w).total :=
  u.preserves h w u.carries
abbrev betti (k:ℕ) := (u.grade h w).map k
def identity (D:Diagram.System G) : Move (Faces.identity G) D D := ⟨fun _ => .id _,fun _ _ _ => rfl⟩
theorem self (k:ℕ) (x) : (identity D).betti h h k x=x := by
  apply Subtype.ext
  obtain ⟨z,hz⟩ := (Evaluation.complex D h).onto x.val
  change ((identity D).cochains h h).total.h x.val=x.val
  rw [←hz,Map.cls];rfl
end Move

namespace Link
variable {S:Grid K G H} {T:Grid L G' H'} {p:Faces G' G} {q:Faces H' H} (u:Link S T p q)
abbrev point (i) : Move q (S.X (p.node i)).space (T.X i).space where
  g l := AlgebraicBundleSheet.pre (u.f i l)
  comm l m e := congrArg AlgebraicBundleSheet.pre (u.inner i l m e)
def Keeps (X:S.Selection) (Y:T.Selection) := ∀i,(u.point i).Keeps (X.Y (p.node i)) (Y.Y i)
variable {X:S.Selection} {Y:T.Selection} (v:u.Keeps X Y)
abbrev maps : Maps p X.block Y.block where
  map i := ((u.point i).maps _ _ (v i)).total
  comm i j e x := by
    funext l n σ
    apply congrArg (x (q.node l) n)
    exact Subtype.ext (congrArg (fun a => (AlgebraicBundleSheet.pre a).comp σ.val) (u.outer i j e l))

theorem preserves : X.partition.grade.Preserves Y.partition.grade (u.maps v).total :=
  shiftGrade _ X.shifted Y.shifted fun i => (u.point i).preserves _ _ (v i)
theorem ordinary : u.Keeps S.ordinary T.ordinary := fun i => (u.point i).carries
theorem tame (E:S.Presentation) (F:T.Presentation) : u.Keeps (S.tame E) (T.tame F) :=
  fun i l _ _ e => ⟨fun _ => mem_univ _,SmoothDescent.tame_forward _ _ (u.f i l) e.2⟩
end Link

end SharpPeriods.DeligneGridMap


end

/-! ## Compatibility with integration and augmentation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGridMap
open Deligne DeligneComplex DeligneDiagram DeligneShift DeligneGrid DeligneSubdiagram
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open scoped AffineRings
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H' : Diagram.Shape}

theorem square {A B C D:System} {P:Grade A} {Q:Grade B} {R:Grade C} {U:Grade D}
    {f:Map A B} {g:Map C D} {r:Map A C} {s:Map B D} (h:Map.Commutes f g r s)
    (hf:P.Preserves Q f) (hg:R.Preserves U g) (hr:P.Preserves R r) (hs:Q.Preserves U s) (k:ℕ)
    (x:P.H k) : hs.map k (hf.map k x)=hg.map k (hr.map k x) := by
  apply Subtype.ext
  obtain ⟨z,hz⟩ := A.onto x.val
  change s.h (f.h x.val)=g.h (r.h x.val)
  rw [←hz,Map.cls,Map.cls,Map.cls,Map.cls]
  exact congrArg D.cls (Subtype.ext (h _))

namespace Link
variable {S:Grid K G H} {T:Grid L G' H'} {p:Faces G' G} {q:Faces H' H} (u:Link S T p q)
    (E:S.Presentation) (F:T.Presentation)
    {D:Diagram.System G} {V:Diagram.System G'} (A:Model S D) (B:Model T V)
    (v:Move p D V)

theorem integral : Map.Commutes (S.integrate E).total (T.integrate F).total u.alg.total
    (u.maps (u.tame E F)).total := by
  intro x
  funext i l
  exact (AlgebraicBundleCompare.square (E (p.node i) (q.node l)) (F i l)
      (u.f i l) (x (p.node i) (q.node l))).symm
theorem restriction : Map.Commutes (S.restrict E).total (T.restrict F).total (u.maps u.ordinary).total
    (u.maps (u.tame E F)).total := fun _ => rfl

def Represents := ∀i l,(A.q (p.node i) (q.node l)).comp ((u.point i).g l)=(v.g i).comp (B.q i l)

variable {A B v}
theorem augment (r:u.Represents A B v) (h:D.Cancel) (w:V.Cancel) :
    Map.Commutes (A.lift h).total (B.lift w).total (v.cochains h w).total (u.maps u.ordinary).total := by
  intro x
  funext i l
  change (Cochains.global ((u.point i).g l)).f
    (DeligneAugmentation.cochain (S.X (p.node i)).square (A.q (p.node i)) (x (p.node i)) (q.node l))=
    DeligneAugmentation.cochain (T.X i).square (B.q i) ((Cochains.global (v.g i)).f (x (p.node i))) l
  by_cases e:H'.level l=0
  · rw [DeligneAugmentation.bottom _ _ _ _ ((q.level l).trans e),DeligneAugmentation.bottom _ _ _ _ e]
    exact congrArg (fun f => (Cochains.global f).f (x (p.node i))) (r i l)
  rw [DeligneAugmentation.above _ _ _ _ ((q.level l).trans_ne e),DeligneAugmentation.above _ _ _ _ e,map_zero]
end Link

end SharpPeriods.DeligneGridMap


end

/-! ## The zigzag on the total complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGridMap
open Deligne DeligneComplex DeligneDiagram DeligneShift DeligneGrid DeligneSubdiagram
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open scoped AffineRings
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H' : Diagram.Shape}

open DeligneColumns

theorem inverse {A B:Block G} {P:Partition A} {Q:Partition B} (v:Comparison P Q) (k:ℕ) :
    Comparison.all v.symm k=(Comparison.all v k).symm :=
  DeligneColumns.symm v.total _ _ _
theorem compose {A B C:Block G} {P:Partition A} {Q:Partition B} {R:Partition C}
    (v:Comparison P Q) (u:Comparison Q R) (k:ℕ) :
    Comparison.all (v.trans u) k=(Comparison.all v k).trans (Comparison.all u k) :=
  DeligneColumns.trans v.total u.total _ (exhaustive Q) _ _

variable {S:Grid K G H} {D:Diagram.System G} (A:Model S D) (h:D.Cancel)
  (E:S.Presentation) (a:S.Smooth)
abbrev compare (k:ℕ) := Comparison.all (A.comparison h E a) k
theorem first : S.P.grade.Preserves (S.tame E).partition.grade (S.integrate E).total :=
  Partition.preserves _ _ _ (aligned S.a (S.tame E).shifted (S.preserves E))
theorem second : S.ordinary.partition.grade.Preserves (S.tame E).partition.grade (S.restrict E).total :=
  Partition.preserves _ _ _ (aligned S.ordinary.shifted (S.tame E).shifted (S.keeps E))
theorem third : (Evaluation.P D h).Preserves S.ordinary.partition.grade (A.lift h).total :=
  Partition.preserves _ _ _ (aligned (DeligneShift.ordinary h) S.ordinary.shifted (A.natural h))

theorem characterized (k:ℕ) (x:S.P.grade.H k) (y:(Evaluation.P D h).H k) :
    compare A h E a k x=y ↔ (first E).map k x=(second E).map k ((third A h).map k y) := by
  unfold compare Model.comparison Grid.bridge
  rw [compose,compose,inverse,inverse,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq,LinearEquiv.symm_apply_eq]
  change (Comparison.all (S.first E a) k).toLinearMap x=
    (Comparison.all (S.second E) k).toLinearMap ((Comparison.all (A.bridge h) k).toLinearMap y) ↔ _
  rw [show (Comparison.all (S.first E a) k).toLinearMap=(first E).map k from computes ..,
    show (Comparison.all (S.second E) k).toLinearMap=(second E).map k from computes ..,
    show (Comparison.all (A.bridge h) k).toLinearMap=(third A h).map k from computes ..]

end SharpPeriods.DeligneGridMap


end

/-! ## Strictness of the induced morphism on mixed structures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGridMap
open Deligne DeligneComplex DeligneDiagram DeligneShift DeligneGrid DeligneSubdiagram
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open scoped AffineRings
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H' : Diagram.Shape}

namespace Link
variable {S:Grid K G H} {T:Grid L G' H'} {p:Faces G' G} {q:Faces H' H} (u:Link S T p q)
    {D:Diagram.System G} {V:Diagram.System G'} {A:Model S D} {B:Model T V}
    {v:Move p D V} (r:u.Represents A B v)
    (h:D.Cancel) (w:V.Cancel) (E:S.Presentation) (F:T.Presentation) (a:S.Smooth) (b:T.Smooth)

include r in
theorem natural (k:ℕ) (x:S.P.grade.H k) :
    compare B w F b k (u.grade.map k x)=v.betti h w k (compare A h E a k x) := by
  let y := compare A h E a k x
  have i := square (u.integral E F) (first E) (first F) u.grade (u.preserves (u.tame E F)) k x
  have s := square (u.restriction E F) (second E) (second F)
    (u.preserves u.ordinary) (u.preserves (u.tame E F)) k ((third A h).map k y)
  have t := square (u.augment r h w) (third A h) (third B w) (v.grade h w) (u.preserves u.ordinary) k y
  apply (characterized B w F b k _ _).mpr
  rw [←i,(characterized A h E a k x y).mp rfl,s,t]

open RelativeBetti
variable {X Y:TopCat.{0}} {M:Set X} {N:Set Y} {f:∀i,C(D.X i,X)} {g:∀i,C(V.X i,Y)}
  {k:ℕ} (l:Hyperdescent.Pair.Resolves D M f k) (l':Hyperdescent.Pair.Resolves V N g k)
  [Module.Finite ℤ (HZ (Cycles.Transport.pair M) k)] [Module.Finite ℤ (HZ (Cycles.Transport.pair N) k)]

variable {h w E F a b}
  (j : DeligneShift.Pure S.a (A.comparison h E a) S.F)
  (o : DeligneShift.Pure T.a (B.comparison w F b) T.F)
  (e : DeligneRational.Defined G) (e' : DeligneRational.Defined G')
  (c : DeligneRational.dual M k →ₗ[ℂ] DeligneRational.dual N k)
  (t : MapsTo c (lattice (Cycles.Transport.pair M) k) (RationalHodge.fractions (lattice (Cycles.Transport.pair N) k)))
  (y : ∀x, DeligneRational.comparison w l' (v.betti h w k x)=c (DeligneRational.comparison h l x))

def morphism : ((j.resolution e).pair l).Morphism ((o.resolution e').pair l') c where
  map := u.alg.total
  grade := u.grade
  hodge := u.filtration
  weight n := u.alg.respects _ _ k n
  rational := t
  comm x := (congrArg (DeligneRational.comparison w l') (u.natural r h w E F a b k x)).trans (y _)
end Link

end SharpPeriods.DeligneGridMap


end

/-! ## Naturality of the full comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGridMap
open Deligne DeligneComplex DeligneDiagram DeligneShift DeligneGrid DeligneSubdiagram
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open scoped AffineRings
variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H' : Diagram.Shape}

attribute [local instance] AlgebraicBundleRelative.scalar

structure Claims : Prop where
  compare : ∀{K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H':Diagram.Shape} {S:Grid K G H} {T:Grid L G' H'}
    {p:Faces G' G} {q:Faces H' H} (u:Link S T p q)
    {D:Diagram.System G} {V:Diagram.System G'} {A:Model S D} {B:Model T V} {v:Move p D V},
    u.Represents A B v → ∀(h:D.Cancel) (w:V.Cancel) (E:S.Presentation) (F:T.Presentation)
    (a:S.Smooth) (b:T.Smooth) (k:ℕ) (x:S.P.grade.H k),
    compare B w F b k (u.grade.map k x)=v.betti h w k (compare A h E a k x)
  filtrations : ∀{K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G H G' H':Diagram.Shape} {S:Grid K G H} {T:Grid L G' H'}
    {p:Faces G' G} {q:Faces H' H} (u:Link S T p q),
    (forms S.a S.F).total.Respects (forms T.a T.F).total u.alg.total ∧
    ∀k n x,x∈((DeligneColumns.columns S.P).total.W (step k n G)).v →
      u.alg.total.f x∈((DeligneColumns.columns T.P).total.W (step k n G')).v
theorem verified : Claims := ⟨@Link.natural,fun u => ⟨u.filtration,u.alg.respects _ _⟩⟩

end SharpPeriods.DeligneGridMap
