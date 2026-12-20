module

public import PeriodDeligneShift
public import PeriodPureCech

@[expose] public section

/-! # De Rham complexes in a diagram of affine presentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGrid
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram AlgebraicBundleBase Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G H : Diagram.Shape}

structure Grid (K : Type) [CommRing K] [Algebra ℂ K] (G H : Diagram.Shape) where
  X : G.Node → Rings K H
  f : ∀i j,G.Edge i j → Morphism (AlgHom.id ℂ K) (X i) (X j)
  cancel : ∀i j l,∑t,∑e:G.Edge i t,∑g:G.Edge t j,
    (G.weight i t e * G.weight t j g) • atom (((f t j g).map l).comp ((f i t e).map l)) = 0

namespace Grid
variable (S : Grid K G H)

theorem through (i j l) {V : Type} [AddCommGroup V] [Module ℂ V]
    (p : ((S.X i).R l →ₐ[ℂ] (S.X j).R l) → V) :
    ∑t,∑e:G.Edge i t,∑g:G.Edge t j,
      (G.weight i t e * G.weight t j g) • p (((S.f t j g).map l).comp ((S.f i t e).map l)) = 0 := by
  have a := congrArg (Cycles.Chains.extend p) (S.cancel i j l)
  simpa only [map_sum,map_smul,extend_atom,map_zero] using a

def arrow (i j) (e : G.Edge i j) : Morphism (AlgHom.id ℂ ℂ) (S.X i).abs (S.X j).abs where
  map := (S.f i j e).map
  base _ _ := AlgHom.commutes _ _
  square := (S.f i j e).square

theorem pull (i j e l k x) : (S.arrow i j e).pull l k x=DeRham.pull ((S.f i j e).map l) k x :=
  (((S.arrow i j e).lift l).pull_congr (RelativeBase.Lift.fixed ((S.f i j e).map l)) rfl x).trans
    (RelativeBase.Lift.fixed_pull _ x)

theorem absolute (i j e x l n) : (S.arrow i j e).rel.f x l n =
    DeRham.pull ((S.f i j e).map l) n (x l n) :=
  S.pull ..

attribute [local instance] AlgebraicBundleRelative.scalar
abbrev alg : Block G where
  X i := (S.X i).absolute
  map i j e := (S.arrow i j e).rel
  cancel i j v := by
    funext l n
    have r := S.through i j l (fun a => DeRham.pull a n (v l n))
    let p : (S.X j).absolute.E →ₗ[ℂ] DeRham.Omega ℂ ((S.X j).R l) n :=
      { toFun x := x l n,map_add' _ _ := rfl,map_smul' _ _ := rfl }
    change p (∑ t,∑e:G.Edge i t,∑g:G.Edge t j,
      (G.weight i t e * G.weight t j g) • (S.arrow t j g).rel.f ((S.arrow i t e).rel.f v))=0
    simp only [map_sum,map_smul]
    refine Eq.trans ?_ r
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => ?_
    apply congrArg (_ • ·)
    change (S.arrow t j g).rel.f ((S.arrow i t e).rel.f v) l n=_
    rw [absolute,absolute,DeRham.pull_comp]

abbrev A : Nodes S.alg := fun i => (S.X i).abs.grade
theorem graded : Graded S.A := fun i j e => (S.arrow i j e).grade
abbrev P := DeligneShift.split S.A S.graded
theorem a : Shifted S.A S.P := shifted _ _
abbrev F : DeligneShift.Flags S.A where
  F i := PureForms.filtration (S.X i).abs
  edge i j e := PureForms.respects _ (S.arrow i j e)

end Grid

end SharpPeriods.DeligneGrid


end

/-! ## Singular and tame cochains of the affine presentations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGrid
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram AlgebraicBundleBase Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G H : Diagram.Shape}

namespace Grid
variable (S : Grid K G H)

structure Selection where
  Y : ∀i,Site (S.X i).space
  forward : ∀i j e,(Y j).Preserves (Y i) (S.f i j e).points

namespace Selection
variable {S} (L : S.Selection)
abbrev term (i) := (L.Y i).total (S.X i).square
abbrev edge (i j) (e : G.Edge i j) := ((L.Y j).pull (L.Y i) (S.f i j e).points
  (S.X j).square (S.X i).square (L.forward i j e)).total

theorem compose (i t j e g v l n) (σ : ↥(((L.Y j).sets l).pick n)) :
    (L.edge t j g).f ((L.edge i t e).f v) l n σ =
      ((L.Y i).sets l).value (v l) n ((AlgebraicBundleSheet.pre (((S.f t j g).map l).comp ((S.f i t e).map l))).comp σ.val) := by
  have a := L.forward t j g l n _ σ.prop
  have b := L.forward i t e l n _ a
  rw [Cochains.Kind.value,dite_eq_left (show (AlgebraicBundleSheet.pre
    (((S.f t j g).map l).comp ((S.f i t e).map l))).comp σ.val ∈ ((L.Y i).sets l).pick n from b)]
  rfl

abbrev block : Block G where
  X := L.term
  map := L.edge
  cancel i j v := by
    funext l n σ
    let p : (L.term j).E →ₗ[ℂ] ℂ := { toFun x := x l n σ,map_add' _ _ := rfl,map_smul' _ _ := rfl }
    change p (∑ t,∑e:G.Edge i t,∑g:G.Edge t j,
      (G.weight i t e * G.weight t j g) • (L.edge t j g).f ((L.edge i t e).f v))=0
    have r := S.through i j l (fun a => ((L.Y i).sets l).value (v l) n ((AlgebraicBundleSheet.pre a).comp σ.val))
    simp only [map_sum,map_smul]
    refine Eq.trans ?_ r
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => ?_
    exact congrArg ((G.weight i t e * G.weight t j g) • ·) (L.compose i t j e g v l n σ)

abbrev inner : Nodes L.block := fun i => (L.Y i).grade (S.X i).square
theorem grade : Graded L.inner := by
  intro i j e
  refine Partition.preserves _ _ _ fun l k x => ?_
  exact (Series.diagonal _ (fun _ _ _ h => funext fun _ => congrFun h _) _ k x).symm


abbrev partition := DeligneShift.split L.inner L.grade
theorem shifted : Shifted L.inner L.partition := DeligneShift.shifted _ _
end Selection

abbrev ordinary : S.Selection where
  Y i := full (S.X i).space
  forward _ _ _ _ _ _ _ _ := mem_univ _
abbrev Presentation := ∀i,(S.X i).Presentation
variable (E : S.Presentation)
abbrev tame : S.Selection where
  Y i := (S.X i).tame (E i)
  forward i j e l _ _ h := ⟨fun _ => mem_univ _,SmoothDescent.tame_forward _ _ ((S.f i j e).map l) h.2⟩
end Grid

end SharpPeriods.DeligneGrid


end

/-! ## The comparison on the whole grid computes ordinary integration on its nodes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGrid
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram AlgebraicBundleBase Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G H : Diagram.Shape}

namespace Grid
variable (S : Grid K G H) (E : S.Presentation)

abbrev restrict : S.ordinary.block.Morphism (S.tame E).block where
  map i := ((S.X i).restrict (E i)).total
  commutes _ _ _ _ := rfl

abbrev integrate : S.alg.Morphism (S.tame E).block where
  map i := ((S.X i).integrate (E i)).total
  commutes i j e x := by
    funext l
    have f : ((S.arrow i j e).rel.f x) l =
      (SmoothDescent.pull ((S.f i j e).map l)).f (x l) := funext fun n => S.absolute i j e x l n
    exact (congrArg (AlgebraicBundleCompare.integrate (E j l) univ).f f).trans
      (AlgebraicBundleCompare.square (E i l) (E j l) ((S.f i j e).map l) (x l))

theorem preserves : Natural (S.integrate E) S.A (S.tame E).inner := fun i => (S.X i).preserve (E i)
theorem keeps : Natural (S.restrict E) S.ordinary.inner (S.tame E).inner :=
  fun i => ((S.X i).tame (E i)).preserve _
theorem captures : Quasi (S.keeps E) := fun i k => (S.keeps E i).bijective k ((S.X i).captures (E i))

abbrev Smooth := ∀i l,Algebra.Smooth ℂ ((S.X i).R l)
variable (w : S.Smooth)

include w in
theorem computes : Quasi (S.preserves E) := fun i k => (S.preserves E i).bijective k
  (((S.X i).integrate (E i)).quasi (fun l => @AlgebraicBundleCompare.smooth _ _ _ (E i l) (w i l)))

abbrev first := lift S.a (S.tame E).shifted (S.preserves E) (S.computes E w)
abbrev second := lift S.ordinary.shifted (S.tame E).shifted (S.keeps E) (S.captures E)
abbrev bridge := (S.first E w).trans (S.second E).symm

theorem integrated (i k) : (Comparison.represented S.a S.ordinary.shifted (S.bridge E w) i k).toLinearMap =
    (S.X i).graded (E i) k := by
  unfold bridge
  rw [Comparison.compose S.a (S.tame E).shifted,Comparison.inverse]
  apply LinearMap.ext;intro x
  let u := Comparison.represented S.a (S.tame E).shifted (S.first E w) i k
  let v := Comparison.represented S.ordinary.shifted (S.tame E).shifted (S.second E) i k
  change v.symm (u x)=(S.X i).graded (E i) k x
  rw [v.symm_apply_eq]
  change u.toLinearMap x=v.toLinearMap _
  have t : u.toLinearMap=(S.preserves E i).map k := atNode ..
  have r : v.toLinearMap=(S.keeps E i).map k := atNode ..
  rw [t,r]
  exact Subtype.ext ((S.X i).determines (E i) x.val).symm
end Grid

end SharpPeriods.DeligneGrid


end

/-! ## Comparison with a diagram of topological spaces resolved by affine grids -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGrid
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram AlgebraicBundleBase Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G H : Diagram.Shape}

variable (S : Grid K G H) (D : Diagram.System G)
structure Model where
  q : ∀ i l,C((S.X i).space.X l,D.X i)
  compatible : ∀i j e l,(q i l).comp ((S.f i j e).point l)=(D.map i j e).comp (q j l)
  augments : ∀i,DeligneAugmentation.Augmented (q i)
  resolves : ∀i k,Hyperdescent.Pair.Resolves (S.X i).space ∅ (q i) k

namespace Model
variable {S D} (T : Model S D) (h : D.Cancel)

abbrev lift : ((full D).block h).Morphism S.ordinary.block where
  map i := DeligneAugmentation.map (S.X i).square (T.q i) (T.augments i)
  commutes i j e x := by
    funext l
    change DeligneAugmentation.cochain (S.X j).square (T.q j) ((Cochains.global (D.map i j e)).f x) l=
      (Cochains.global ((S.f i j e).point l)).f (DeligneAugmentation.cochain (S.X i).square (T.q i) x l)
    by_cases p:H.level l=0
    · rw [DeligneAugmentation.bottom _ _ _ l p,DeligneAugmentation.bottom _ _ _ l p]
      exact congrArg (fun f => (Cochains.global f).f x) (T.compatible i j e l).symm
    rw [DeligneAugmentation.above _ _ _ l p,DeligneAugmentation.above _ _ _ l p,map_zero]

theorem natural : Natural (T.lift h) (DeligneShift.singular h) S.ordinary.inner :=
  fun i => DeligneAugmentation.preserve _ _ (T.augments i)
theorem quasi : Quasi (T.natural h) := fun i k => DeligneAugmentation.bijective _ _ (T.augments i) (T.resolves i k)
abbrev bridge := DeligneShift.lift (ordinary h) S.ordinary.shifted (T.natural h) (T.quasi h)

variable (E : S.Presentation) (w : S.Smooth)
abbrev comparison := (S.bridge E w).trans (T.bridge h).symm

abbrev classes (i k) := DeligneRational.dual (∅:Set (D.X i)) k
def period (i k) : (S.X i).abs.H k →ₗ[ℂ] classes (D:=D) i k :=
  (DeligneRational.comparison (S.X i).square (T.resolves i k)).toLinearMap.comp ((S.X i).graded (E i) k)
abbrev absolute (i k) := DeligneAugmentation.kronecker (S.X i).square (T.q i) (T.augments i) (T.resolves i k)
abbrev compose (i k) := (node S.a (T.comparison h E w) i k).trans (T.absolute i k)

theorem identifies (i k) : (T.compose h E w i k).toLinearMap=T.period E i k := by
  unfold compose node comparison
  rw [Comparison.compose S.a S.ordinary.shifted,Comparison.inverse]
  apply LinearMap.ext
  intro x
  let u := Comparison.represented S.a S.ordinary.shifted (S.bridge E w) i k
  let v := Comparison.represented (ordinary h) S.ordinary.shifted (T.bridge h) i k
  change DeligneRational.comparison _ _ ((T.natural h i).map k (v.symm (u x)))=_
  rw [← show v.toLinearMap=(T.natural h i).map k from atNode ..]
  change DeligneRational.comparison _ _ (v (v.symm (u x)))=_
  rw [v.apply_symm_apply]
  exact congrArg _ (LinearMap.congr_fun (S.integrated E w i k) x)
end Model

end SharpPeriods.DeligneGrid


end

/-! ## A sufficient condition entirely on the individual node cohomologies -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGrid
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram AlgebraicBundleBase Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G H : Diagram.Shape}

namespace Model
open RelativeBetti RationalHodge
variable {S : Grid K G H} {D : Diagram.System G}
    (T : Model S D) (E : S.Presentation) (w : S.Smooth) (h : D.Cancel)

abbrev pair (D : Diagram.System G) (i) := Cycles.Transport.pair (∅:Set (D.X i))
abbrev Finite (D : Diagram.System G) := ∀i k, Module.Finite ℤ (HZ (pair D i) k)
variable [Finite D]
abbrev involution (D : Diagram.System G) [Finite D] (i k) := Conjugation.lattice (RelativeBetti.full (pair D i) k)
abbrev step (i k p) := (PureForms.F (S.X i).abs k p).map (T.period E i k)

omit [Finite D] in
theorem down (i k) : Antitone (T.step E i k) := fun _ _ e =>
  Submodule.map_mono ((PureForms.filtration _).mono k e)

structure Criteria : Prop where
  strict : ∀i,(PureForms.filtration (S.X i).abs).Strict
  opposed : ∀i k p,IsCompl (T.step E i k p)
    ((T.step E i k ((k:ℤ)+1-p)).comap (involution D i k).bar)

variable (r : DeligneRational.Defined H)
include r in
theorem real (i k) :
    (J S.a (T.comparison h E w) i k).Real (involution D i k) (T.compose h E w i k).toLinearMap := by
  let e := node S.a (T.comparison h E w) i k
  have one : (J S.a (T.comparison h E w) i k).Real (DeligneAugmentation.starOrdinary (D.X i) k) e.toLinearMap :=
    ((DeligneAugmentation.starOrdinary _ _).real_transfer e.symm).symm
  have two := DeligneAugmentation.lattice (S.X i).square (T.q i) (T.augments i) (T.resolves i k) r
  exact fun x => (congrArg (T.absolute i k) (one x)).trans (two _)

include r in
theorem descent (p : T.Criteria E) : DeligneShift.Pure S.a (T.comparison h E w) S.F where
  strict := p.strict
  opposed i k := by
    let X := (involution D i k).flags (T.step E i k) (T.down E i k)
    have e : ((J S.a (T.comparison h E w) i k).flags (PureForms.F (S.X i).abs k)
      ((PureForms.filtration _).mono k)).Identifies X (T.compose h E w i k) :=
        DeligneComplex.identifies (T.real E w h r i k) (fun _ => by rw [identifies])
    have b : X.Pure k := (Conjugation.pure_iff _).mpr ⟨by
      refine ⟨⟨0,?_⟩,⟨k+1,?_⟩⟩
      · unfold step
        rw [PureForms.exhaustive _ _ le_rfl,←identifies T h E w,Submodule.map_top,LinearEquiv.range]
      unfold step
      rw [PureForms.separated _ _ (by omega),Submodule.map_bot],p.opposed i k⟩
    exact b.move e.symm

def resolution (q : DeligneRational.Defined G) (p : T.Criteria E) : DeligneGeometry.Resolution D h q :=
  (T.descent E w h r p).resolution q
end Model

end SharpPeriods.DeligneGrid


end

/-! ## Closed statements for descent through a grid -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGrid
open Deligne DeligneComplex DeligneDiagram DeligneShift AlgebraicBundleLine AlgebraicBundleGM
open AlgebraicBundleDiagram AlgebraicBundleBase Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G H : Diagram.Shape}

structure Claims : Prop where
  comparison : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G H:Diagram.Shape}
    {S:Grid K G H}{D:Diagram.System G}(T:Model S D)(h:D.Cancel)(E:S.Presentation)(w:S.Smooth) i k,
    (T.compose h E w i k).toLinearMap=T.period E i k
  descent : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G H:Diagram.Shape}
    {S:Grid K G H}{D:Diagram.System G}
    (T:Model S D)(E:S.Presentation)(w:S.Smooth)(h:D.Cancel) [Model.Finite D],
    DeligneRational.Defined H → T.Criteria E → DeligneShift.Pure S.a (T.comparison h E w) S.F
  resolution : ∀{K:Type} [CommRing K] [Algebra ℂ K] {G H:Diagram.Shape}
    {S:Grid K G H}{D:Diagram.System G} (T:Model S D)(E:S.Presentation)(w:S.Smooth)
    (h:D.Cancel) [Model.Finite D] (r:DeligneRational.Defined H) (q:DeligneRational.Defined G)(p:T.Criteria E),
    (T.resolution E w h r q p).F.Strict ∧
    (∀k n x,x∈((T.resolution E w h r q p).W.W (DeligneShift.step k n G)).v ↔
      ∀i,n<(k:ℤ)-G.level i → (show S.alg.E from x) i=0) ∧
    (∀j x,x∈(T.resolution E w h r q p).F.sub j ↔
      ∀i l (n:ℕ),(n:ℤ)<j → (show S.alg.E from x) i l n=0)

theorem verified : Claims :=
  ⟨@Model.identifies,@Model.descent,fun T E w h _ r q p => realizes (T.descent E w h r p) q⟩

end SharpPeriods.DeligneGrid
