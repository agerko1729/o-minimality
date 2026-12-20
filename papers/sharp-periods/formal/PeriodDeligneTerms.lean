module

public import PeriodDeligneLayouts

@[expose] public section

/-! # A diagram of schemes and its realization on complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTerms
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas DeligneLayouts
open AlgebraicBundleDiagram AlgebraicBundleCech DeligneGrid Cycles.Chains
open scoped Schemes AffineRings
variable {G : Diagram.Shape}

abbrev continuousMap {X Y:Space} (f:X⟶Y) : C(DeligneCech.points X,DeligneCech.points Y) :=
  ⟨Schemes.along f,continuous_along f⟩
abbrev system (B : Objects G) : Diagram.System G where
  X i := DeligneCech.points (B.X i)
  map i j e := continuousMap (B.f i j e)

def Cancel (B : Objects G) := ∀ i j, ∑ t,∑ e:G.Edge i t,∑ f:G.Edge t j,
  (G.weight i t e*G.weight t j f) • atom (B.f t j f ≫ B.f i t e)=0

namespace Cancel
variable {B : Objects G} (h : Cancel B)
include h
theorem through (i j) {M:Type} [AddCommGroup M] [Module ℂ M] (p:(B.X j⟶B.X i) → M) :
    ∑ t,∑ e:G.Edge i t,∑ f:G.Edge t j,(G.weight i t e*G.weight t j f) • p (B.f t j f ≫ B.f i t e)=0 := by
  have a := congrArg (Cycles.Chains.extend p) (h i j)
  simpa only [map_sum,map_smul,map_zero,extend_atom] using a
theorem system : (system B).Cancel := by
  intro i j
  refine Eq.trans ?_ (h.through i j (fun f => atom (continuousMap f)))
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => ?_
  exact congrArg (fun a => (G.weight i t e*G.weight t j g) • atom a)
    (ContinuousMap.ext (fun x => Category.assoc x (B.f t j g) (B.f i t e)))
end Cancel

def vacuous {X Y : Space} [IsEmpty X.left] : X⟶Y :=
  Over.homMk (isInitialOfIsEmpty.to Y.left) (isInitialOfIsEmpty.hom_ext _ _)
abbrev slot (B:Objects G) (i:G.Node) := structureMap (B.X i)
abbrev bare (B:Objects G) (i:G.Node) := mark (B.X i)

variable {B : Objects G} {m:ℕ}
def arrow (L:B.Layout m) (i j) (e:G.Edge i j) :
    CoverMap (slot B i) (bare B i) (L.C i) (slot B j) (bare B j) (L.C j) (AlgHom.id ℂ ℂ) where
  proj := B.f i j e
  rel := vacuous
  slot := PureActions.point_unique _ _
  pair := PureActions.unmarked _ _
  inside := L.maps i j e

abbrev SchemesAt (L:B.Layout m) := ∀i,Regions (L.C i) (bare B i)
abbrev shape (m:ℕ) := Cech.shape m

variable {L:B.Layout m} (A:SchemesAt L)
abbrev charts (i) := diagram (A i) (slot B i)
def links (i j) (e:G.Edge i j) : AlgebraicBundleBase.Morphism (AlgHom.id ℂ ℂ)
    (charts A i) (charts A j) where
  map := (arrow L i j e).ring (A i) (A j)
  base l := DFunLike.congr_fun ((arrow L i j e).ring_base (A i) (A j) l)
  square l l' f := DFunLike.congr_fun ((arrow L i j e).ring_comm (A i) (A j) l l' (Cech.adj f).subset)
theorem law (i j e l) : specMap ((links A i j e).map l) ≫ (A i l).into=(A j l).into ≫ B.f i j e := by
  change specMap ((arrow L i j e).ring (A i) (A j) l) ≫ _=_
  rw [CoverMap.ring,spec_recover,CoverMap.lift_fac];rfl

end SharpPeriods.DeligneTerms


end

/-! ## The double Čech and scheme diagram with its integration maps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTerms
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas DeligneLayouts
open AlgebraicBundleDiagram AlgebraicBundleCech DeligneGrid Cycles.Chains
open scoped Schemes AffineRings
variable {G : Diagram.Shape}
variable {B : Objects G} {m:ℕ} {L:B.Layout m} (A:SchemesAt L) (h : Cancel B)

abbrev Hom (i j : G.Node) (l : Cech.Index m) := (A i l).ring →ₐ[ℂ] (A j l).ring
def names (i j l) (g:B.X j⟶B.X i) (r:Hom A i j l) :=
  specMap r ≫ (A i l).into=(A j l).into ≫ g
def near (i j l) (g:B.X j⟶B.X i) : Cycles.Chains.Free (Hom A i j l) :=
  if p:∃r,names A i j l g r then atom p.choose else 0
theorem computed (i j l g r) (p:names A i j l g r) : near A i j l g=atom r := by
  have q : ∃r,names A i j l g r := ⟨r,p⟩
  rw [near,dite_eq_left q]
  exact congrArg atom (spec_inj ((A i).inject l (q.choose_spec.trans p.symm)))

theorem names_comp {i t j l g r g' r'} (p : names A i t l g r) (u : names A t j l g' r') :
    names A i j l (g' ≫ g) (r'.comp r) := by
  unfold names at *
  rw [spec_comp,Category.assoc,p,←Category.assoc,u,Category.assoc]

def grid : Grid ℂ G (shape m) where
  X := charts A
  f := links A
  cancel i j l := by
    refine Eq.trans ?_ (h.through i j (near A i j l))
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun g _ => ?_
    apply congrArg (_ • ·)
    symm
    apply computed
    exact names_comp A (law A i t e l) (law A t j g l)

def model : Model (grid A h) (system B) where
  q i := DeligneCech.chart (A i) (slot B i)
  compatible i j e l := by
    apply ContinuousMap.ext
    intro x
    exact (arrow L i j e).points (A i) (A j) l ⟨x,show ⊥≤RingHom.ker x.toRingHom from bot_le⟩
  augments i := DeligneCech.augmented (A i) (slot B i)
  resolves i k := DeligneCech.resolves_at (A i) (slot B i) k

abbrev Frames := ∀i,AffineRings.Layout ((A i).covering (slot B i)).cochains
def frames (E:Frames A) : (grid A h).Presentation := fun i => DeligneCech.frames (A i) (slot B i) (E i)
abbrev reference : Frames A := fun i => PureFibers.layout (slot B i) (bare B i) (A i)
theorem reads (E:Frames A) (i k j) :
    (model A h).step (frames A h E) i k j=
      DeligneCech.step (A i) (slot B i) (DeligneCech.empty (bare B i)) (E i) k j := rfl

end SharpPeriods.DeligneTerms


end

/-! ## An intrinsic purity hypothesis on each smooth scheme, independent of its affine presentation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTerms
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas DeligneLayouts
open AlgebraicBundleDiagram AlgebraicBundleCech DeligneGrid Cycles.Chains
open scoped Schemes AffineRings
variable {G : Diagram.Shape}
variable {B : Objects G} {m:ℕ} {L:B.Layout m} (A:SchemesAt L) (h : Cancel B)

attribute [local instance] PureAtlas.smooth
open Deligne
section
variable (X : Space)
abbrev H (k : ℕ) := PureCech.Dual (b:=mark X) (structureMap X) k PureCech.idPoint
class Pure : Prop where
  [smooth : Smooth (structureMap X).left]
  [separated : IsSeparated (structureMap X).left]
  [compact : CompactSpace X.left]
  strict : PureFibers.strict (structureMap X) (mark X)
  opposed : ∀k p, IsCompl (PureFibers.canonical (structureMap X) (mark X) k p)
    ((PureFibers.canonical (structureMap X) (mark X) k ((k:ℤ)+1-p)).comap
      (RationalHodge.conjugate (PureAtlas.full (structureMap X) (mark X) k)))
attribute [instance] Pure.smooth Pure.separated Pure.compact
variable [Pure X]
abbrev F (k) := PureFibers.canonical (structureMap X) (mark X) k
abbrev J (k) := Conjugation.lattice (PureAtlas.full (structureMap X) (mark X) k)
theorem pure (k) : ((J X k).flags (F X k) (PureFibers.bounded ..).1).Pure k := by
  obtain ⟨_,u,v⟩ := PureFibers.bounded (structureMap X) (mark X) k
  exact (Conjugation.pure_iff _).mpr ⟨⟨⟨0,u _ le_rfl⟩,⟨k+1,v _ (by omega)⟩⟩,Pure.opposed k⟩
end

variable [∀i,Pure (B.X i)]
def regions (L:B.Layout m) : SchemesAt L := by
  intro i
  have := Schemes.locallyFinite (slot B i)
  have := Schemes.separated (slot B i)
  exact (L.C i).regions (bare B i)

theorem smooth : (grid A h).Smooth := fun i j => PureCech.complex_smooth (A i) (slot B i) j
theorem finite (B:Objects G) [∀i,Pure (B.X i)] : Model.Finite (system B) :=
  fun i k => DeligneCech.finite (slot B i) (DeligneCech.empty (bare B i)) k
attribute [local instance] finite

theorem criteria (E : Frames A) : (model A h).Criteria (frames A h E) where
  strict i := (DeligneCech.strict (A i) (slot B i)).mpr Pure.strict
  opposed i k p := by
    let u := model A h
    let t := DeligneCech.backward (slot B i) (DeligneCech.empty (bare B i)) k
    let K := Model.involution (system B) i k
    let S := u.step (frames A h E) i k
    have maps (j) : (S j).map t.toLinearMap=F (B.X i) k j := by
      change (DeligneCech.step (A i) (slot B i) (DeligneCech.empty (bare B i)) (E i) k j).map _=_
      exact (DeligneCech.orth (A i) (slot B i) (DeligneCech.empty (bare B i)) (E i) k j).trans (congrFun (PureFibers.computes _ _ (A i) (E i) k).symm _)
    have r : K.Real (J (B.X i) k) t.toLinearMap :=
      fun x => (PureTransfer.compatible (RelativeBetti.full (Model.pair (system B) i) k)
        (PureAtlas.full (slot B i) (bare B i) k) t (fun y => (DeligneCech.integral (slot B i) (DeligneCech.empty (bare B i)) k y).symm) x).symm
    have e : (K.flags S (u.down _ _ _)).Identifies
        ((J (B.X i) k).flags (F (B.X i) k) (PureFibers.bounded ..).1) t :=
      DeligneComplex.identifies r maps
    exact ((pure _ k).move e.symm).opposed false p

variable (q : DeligneRational.Defined G) (E : Frames A)
def resolution := (model A h).resolution (frames A h E) (smooth A h) h.system
  (DeligneCech.defined m) q (criteria A h E)

end SharpPeriods.DeligneTerms


end

/-! ## A mixed Hodge structure on relative Betti cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTerms
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas DeligneLayouts
open AlgebraicBundleDiagram AlgebraicBundleCech DeligneGrid Cycles.Chains
open scoped Schemes AffineRings
variable {G : Diagram.Shape}
variable {B : Objects G} {m:ℕ} {L:B.Layout m} (A:SchemesAt L) (h : Cancel B)
variable [∀i,Pure (B.X i)] (q : DeligneRational.Defined G) (E : Frames A)
    {X : TopCat.{0}} {V : Set X} {f : ∀i,C((system B).X i,X)} {k : ℕ}
    (z : Hyperdescent.Pair.Resolves (system B) V f k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair V) k)]

abbrev object := (resolution A h q E).pair z
abbrev mixed := (object A h q E z).structure'

abbrev weights (n:ℤ) :=
  ((DeligneColumns.columns ((full (system B)).split h.system)).total.onWeight k
    (DeligneShift.step k n G)).map (DeligneRational.comparison h.system z).toLinearMap

theorem weight (n:ℤ) : (mixed A h q E z).W n=weights h z n :=
  (resolution A h q E).weight k _ (DeligneRational.comparison h.system z)
    (DeligneRational.real h.system z q) (DeligneRational.defined h.system z q) n

theorem hodge (p:ℤ) : (mixed A h q E z).F p=
    ((DeligneShift.forms (grid A h).a (grid A h).F).total.on k p).map
      (object A h q E z).compare.toLinearMap := rfl

theorem computes (p:ℤ) (x : RelativeBetti.Cohomology (Cycles.Transport.pair V) k) :
    x∈(mixed A h q E z).F p ↔ ∃ v:(grid A h).alg.total.Z,
      (grid A h).P.grade.part k v.val=v.val ∧
      (∀i l (n:ℕ),(n:ℤ)<p → v.val i l n=0) ∧
      (object A h q E z).compare ((grid A h).P.grade.at' k ((grid A h).alg.total.cls v))=x := by
  let S := grid A h
  let F := (DeligneShift.forms S.a S.F).total
  let g : S.P.grade.H k ≃ₗ[ℂ] _ := (object A h q E z).compare
  change x∈(F.on k p).map g.toLinearMap ↔ _
  constructor
  · rintro ⟨u,hu,t⟩
    obtain ⟨v,hv,d,e⟩ := (F.mem k p u).mp hu
    exact ⟨v,hv,d,(congrArg g ((congrArg _ e).trans (S.P.grade.fixes k u))).trans t⟩
  rintro ⟨v,_,t,rfl⟩
  exact ⟨_,⟨v,t,rfl⟩,rfl⟩

theorem strict : (resolution A h q E).F.Strict :=
  (resolution A h q E).pure.strict_total (resolution A h q E).complete

theorem exists_layout (B:Objects G) [∀i,Pure (B.X i)] (r : ∀i,AF (B.X i)) :
    ∃ m, ∃L:B.Layout m, Nonempty (SchemesAt L) := by
  obtain ⟨m,⟨L⟩⟩ := B.exists_cover (B.of_AF r)
  exact ⟨m,L,⟨regions L⟩⟩

end SharpPeriods.DeligneTerms


end

/-! ## Geometric descent on schemes whose individual ordinary form complexes are pure -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTerms
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas DeligneLayouts
open AlgebraicBundleDiagram AlgebraicBundleCech DeligneGrid Cycles.Chains
open scoped Schemes AffineRings
variable {G : Diagram.Shape}

structure Claims : Prop where
  layout : ∀{G:Diagram.Shape}(B:Objects G) [∀i,Pure (B.X i)],
    (∀i,AF (B.X i)) → ∃m,∃L:B.Layout m,Nonempty (SchemesAt L)
  strict : ∀{G:Diagram.Shape}{B:Objects G} {m:ℕ} {L:B.Layout m}
    (A:SchemesAt L) (h:Cancel B) [∀i,Pure (B.X i)] (q:DeligneRational.Defined G) (E:Frames A),
      (resolution A h q E).F.Strict
  periods : ∀{G:Diagram.Shape}{B:Objects G} {m:ℕ} {L:B.Layout m}
    (A:SchemesAt L) (h:Cancel B) [∀i,Pure (B.X i)] (q:DeligneRational.Defined G) (E:Frames A)
    {X : TopCat.{0}} {V : Set X} {f : ∀i,C((system B).X i,X)} {k : ℕ}
    (z : Hyperdescent.Pair.Resolves (system B) V f k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair V) k)],
    (∀n,(mixed A h q E z).W n=weights h z n) ∧
      ∀(p:ℤ)(x:RelativeBetti.Cohomology (Cycles.Transport.pair V) k),
      x∈(mixed A h q E z).F p ↔ ∃ v:(grid A h).alg.total.Z,
      (grid A h).P.grade.part k v.val=v.val ∧
      (∀i l (n:ℕ),(n:ℤ)<p → v.val i l n=0) ∧
      (object A h q E z).compare ((grid A h).P.grade.at' k ((grid A h).alg.total.cls v))=x
theorem verified : Claims :=
  ⟨@exists_layout,@strict,fun {_ _ _ _} A h _ q E {_ _ _ _} z _ => ⟨weight A h q E z,computes A h q E z⟩⟩

end SharpPeriods.DeligneTerms
