module

public import PeriodDeligneCanonical
public import PeriodDelignePullback

@[expose] public section

/-! # Affine preimages inside an affine chart for a separated target -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNatural
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneGrid DeligneGridMap DeligneSubdiagram
open DeligneCanonical
open scoped Schemes AffineRings
variable {G H : Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    {m n:ℕ} {L:B.Layout m} {U:D.Layout n}

theorem chart {X Y:Space} (f:X⟶Y) [IsSeparated Y.hom] (a:Chart X) (b:Chart Y) :
    ∃c:Chart X,c.support=a.support∩f.left ⁻¹' b.support := by
  let p := (a.enter ≫ f).left
  have : IsAffineHom (p ≫ Y.hom) := inferInstance
  have : IsAffineHom p := IsAffineHom.of_comp p Y.hom
  let W := p ⁻¹ᵁ b.enter.left.opensRange
  obtain ⟨s,hs⟩ := PureActions.supporting (X:=Schemes.affine a.ring) W
    ((isAffineOpen_opensRange _).preimage p)
  have : IsOpenImmersion (s.enter ≫ a.enter).left :=
    inferInstanceAs (IsOpenImmersion (s.enter.left ≫ a.enter.left))
  let c : Chart X := {ring:=s.ring,enter:=s.enter ≫ a.enter}
  refine ⟨c,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨⟨s.enter.left x,rfl⟩,hs.subset (mem_range_self x)⟩
  rintro _ ⟨⟨x,rfl⟩,hx⟩
  obtain ⟨y,rfl⟩ := hs.superset hx
  exact ⟨y,rfl⟩

abbrev compatible (v:Motion p B D) (L:B.Layout m) (T:D.Layout m) :=
  ∀i j,MapsTo (v.g i).left ((T.C i).chart j).support ((L.C (p.node i)).chart j).support

variable (v:Motion p B D) (L:B.Layout m) (U:D.Layout n)
abbrev index (m n:ℕ) := Fin m × Option (Fin n)
abbrev left (i:G.Node) (s:index m n) := (L.C i).chart s.1
def target (i:H.Node) (s:index m n) : Set (D.X i).left :=
  match s.2 with
  | none => ∅
  | some a => ((U.C i).chart a).support∩(v.g i).left ⁻¹' (left L (p.node i) s).support

theorem closed (i j) (e:H.Edge i j) (s:index m n) :
    MapsTo (D.f i j e).left (target v L U j s) (target v L U i s) := by
  rcases s with ⟨l,_|k⟩
  · exact fun _ hx => hx.elim
  intro x hx
  have a := (L.maps _ _ (p.edge i j e) l) hx.2
  have b := congrArg (fun g:D.X j⟶B.X (p.node i) => g.left x) (v.comm i j e)
  change (B.f _ _ (p.edge i j e)).left ((v.g j).left x)=(v.g i).left ((D.f i j e).left x) at b
  rw [b] at a
  exact ⟨U.maps i j e k hx.1,a⟩

theorem covered (i:H.Node) (x:(D.X i).left) : ∃s,x∈target v L U i s := by
  obtain ⟨a,ha⟩ := (U.C i).covers x
  obtain ⟨b,hb⟩ := (L.C (p.node i)).covers ((v.g i).left x)
  exact ⟨(b,some a),ha,hb⟩

end SharpPeriods.DeligneNatural


end

/-! ## Constructing simultaneous covers from any two compatible layouts -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNatural
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneGrid DeligneGridMap DeligneSubdiagram
open DeligneCanonical
open scoped Schemes AffineRings
variable {G H : Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    {m n:ℕ} {L:B.Layout m} {U:D.Layout n}

variable (v:Motion p B D) (L:B.Layout m) (U:D.Layout n) [∀i,Pure (B.X i)]

theorem choose (i:H.Node) (z:index m n) : ∃c:Chart (D.X i),c.support=target v L U i z := by
  rcases z with ⟨k,_|l⟩
  · exact PureActions.supporting _ (isAffineOpen_bot _)
  have : IsSeparated (B.X (p.node i)).hom := Pure.separated
  exact chart _ _ _

theorem simultaneous (l:B.HasLayouts) (r:D.HasLayouts) :
    ∃t,∃S:B.Layout t,∃T:D.Layout t,compatible v S T := by
  obtain ⟨m,⟨A⟩⟩ := l
  obtain ⟨n,⟨C⟩⟩ := r
  let e := Fintype.equivFin (index m n)
  choose z hz using choose v A C
  let S : B.Layout _ := {
    C i := ⟨fun j => left A i (e.symm j),fun x => by
      obtain ⟨j,hj⟩ := (A.C i).covers x
      exact ⟨e (j,none),by rw [e.symm_apply_apply];exact hj⟩⟩
    maps i j f k := A.maps i j f (e.symm k).1 }
  let T : D.Layout _ := {
    C i := ⟨fun j => z i (e.symm j),fun x => by
      obtain ⟨j,hj⟩ := covered v A C i x
      exact ⟨e j,by rw [e.symm_apply_apply,hz];exact hj⟩⟩
    maps i j f k := by
      change MapsTo _ (z j _).support (z i _).support
      rw [hz,hz]
      exact closed v A C i j f _ }
  refine ⟨_,S,T,fun i j => ?_⟩
  change MapsTo _ (z i (e.symm j)).support (left A _ (e.symm j)).support
  rw [hz]
  rcases e.symm j with ⟨a,_|b⟩
  · exact fun _ t => t.elim
  exact fun _ t => t.2

end SharpPeriods.DeligneNatural


end

/-! ## Naturality and strictness of the mixed structures -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNatural
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneGrid DeligneGridMap DeligneSubdiagram
open DeligneCanonical
open scoped Schemes AffineRings
variable {G H : Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    {m n:ℕ} {L:B.Layout m} {U:D.Layout n}

variable (v:Motion p B D) {T:D.Layout m} (t:compatible v L T)
def arrow (i) : CoverMap (slot B (p.node i)) (bare B (p.node i)) (L.C (p.node i))
    (slot D i) (bare D i) (T.C i) (AlgHom.id ℂ ℂ) where
  proj := v.g i
  rel := vacuous
  slot := PureActions.point_unique _ _
  pair := PureActions.unmarked _ _
  inside := t i

def trace (A:SchemesAt L) (C:SchemesAt T) : Trace v A C (Faces.identity (shape m)) where
  f i := (arrow v t i).ring (A (p.node i)) (C i)
  law i j := by
    change specMap ((arrow v t i).ring (A (p.node i)) (C i) j) ≫ (A (p.node i) j).into=_
    rw [CoverMap.ring,spec_recover,CoverMap.lift_fac];rfl

variable (h:Cancel B) (r:Cancel D)
    [∀i,Pure (B.X i)] [∀i,Pure (D.X i)] (u:DeligneRational.Defined G) (w:DeligneRational.Defined H)
    {X Y:TopCat.{0}} {M:Set X} {N:Set Y} {f:∀i,C((system B).X i,X)} {g:∀i,C((system D).X i,Y)}
    {k:ℕ} (l:Hyperdescent.Pair.Resolves (system B) M f k) (s:Hyperdescent.Pair.Resolves (system D) N g k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair N) k)]
    (a:B.HasLayouts) (b:D.HasLayouts) (c:Cycles.Transport.pair N ⟶ Cycles.Transport.pair M)
    (e:DelignePullback.Compatible v.move f g (Cycles.Chains.underlying c))

include e in
theorem natural : (canonical h u l a).Maps (canonical r w s b) (RelativeBetti.pull k c) := by
  obtain ⟨_,S,T,t⟩ := simultaneous v a b
  let A := regions S
  let C := regions T
  rw [DeligneCanonical.computes A _ _ (reference A),DeligneCanonical.computes C _ _ (reference C)]
  refine ((trace v t A C).morphism h r u w _ _ l s _ ?_ (DelignePullback.betti v.move h.system r.system l s c e)).maps
  exact fun _ hx => ⟨1,by decide,by simpa using RelativeBetti.integral_pull k c hx⟩

include e in
theorem strict (i:ℤ) :
    ((canonical h u l a).F i).map (RelativeBetti.pull k c)=(canonical r w s b).F i ⊓ (RelativeBetti.pull k c).range ∧
    ((canonical h u l a).W i).map (RelativeBetti.pull k c)=(canonical r w s b).W i ⊓ (RelativeBetti.pull k c).range :=
  (natural v h r u w l s a b c e).strict i

variable {g':∀i,C((system D).X i,X)} (s':Hyperdescent.Pair.Resolves (system D) M g' k)
theorem independent (t:∀i,H.level i=0 → (f (p.node i)).comp (v.move.g i)=g' i) :
    canonical h u l a=canonical r w s' b := by
  let c := 𝟙 (Cycles.Transport.pair M)
  have o := natural v h r u w l s' a b c (fun i hi => t i hi)
  have d : RelativeBetti.pull k c=LinearMap.id := by
    unfold RelativeBetti.pull c
    rw [CategoryTheory.Functor.map_id];rfl
  rw [d] at o
  exact DeligneGeometry.Mixed.independent o.weight o.hodge

end SharpPeriods.DeligneNatural


end

/-! ## Independence under zigzags of comparable resolutions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneNatural
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneGrid DeligneGridMap DeligneSubdiagram
open DeligneCanonical
open scoped Schemes AffineRings
variable {G H : Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    {m n:ℕ} {L:B.Layout m} {U:D.Layout n}

structure Resolution {X:TopCat.{0}} (M:Set X) (k:ℕ) where
  G : Diagram.Shape
  B : Objects G
  h : Cancel B
  [pure : ∀i,Pure (B.X i)]
  defined : DeligneRational.Defined G
  f : ∀i,C((system B).X i,X)
  resolves : Hyperdescent.Pair.Resolves (system B) M f k
  has : B.HasLayouts
attribute [instance] Resolution.pure
namespace Resolution
variable {X Y:TopCat.{0}} {M:Set X} {N:Set Y} {k:ℕ} (S:Resolution M k) (T:Resolution N k)
structure Morphism (c:Cycles.Transport.pair N ⟶ Cycles.Transport.pair M) where
  faces : Faces T.G S.G
  map : Motion faces S.B T.B
  over' : DelignePullback.Compatible map.move S.f T.f (Cycles.Chains.underlying c)

def Related (T:Resolution M k) := Nonempty (S.Morphism T (𝟙 _))
def Connected (T:Resolution M k) := Relation.EqvGen Related S T
variable [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]
  [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair N) k)]
abbrev mixed := canonical S.h S.defined S.resolves S.has
theorem computes {L:S.B.Layout m} (A:SchemesAt L) (E:Frames A) :
    S.mixed=DeligneTerms.mixed A S.h S.defined E S.resolves := DeligneCanonical.computes ..

variable {S T}
theorem Morphism.maps {c:Cycles.Transport.pair N ⟶ Cycles.Transport.pair M} (u:S.Morphism T c) :
    S.mixed.Maps T.mixed (RelativeBetti.pull k c) :=
  natural u.map _ _ _ _ S.resolves T.resolves S.has T.has c u.over'
theorem agrees {T:Resolution M k} (v:S.Connected T) : S.mixed=T.mixed := by
  induction v with
  | rel S T h => exact independent h.some.map _ _ _ _ S.resolves S.has T.has T.resolves h.some.over'
  | refl _ => rfl
  | symm _ _ _ e => exact e.symm
  | trans _ _ _ _ _ e g => exact e.trans g
end Resolution

structure Claims : Prop where
  compatible : ∀{G H:Diagram.Shape} {B:Objects G} {D:Objects H} {p:Faces H G}
    (v:Motion p B D) [∀i,Pure (B.X i)], B.HasLayouts → D.HasLayouts →
      ∃t,∃S:B.Layout t,∃T:D.Layout t,DeligneNatural.compatible v S T
  strict : ∀{X Y:TopCat.{0}} {M:Set X} {N:Set Y} {k:ℕ} {S:Resolution M k} {T:Resolution N k}
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair N) k)]
    {c:Cycles.Transport.pair N ⟶ Cycles.Transport.pair M}, S.Morphism T c →
      ∀i,(S.mixed.F i).map (RelativeBetti.pull k c)=T.mixed.F i ⊓ (RelativeBetti.pull k c).range ∧
      (S.mixed.W i).map (RelativeBetti.pull k c)=T.mixed.W i ⊓ (RelativeBetti.pull k c).range
  independent : ∀{X:TopCat.{0}} {M:Set X} {k:ℕ} {S T:Resolution M k}
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)], S.Connected T → S.mixed=T.mixed
theorem verified : Claims := ⟨@simultaneous,fun u i => u.maps.strict i,fun e => Resolution.agrees e⟩

end SharpPeriods.DeligneNatural
