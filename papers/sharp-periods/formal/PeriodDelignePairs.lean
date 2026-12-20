module

public import PeriodDeligneNatural
public import PeriodDeligneLineBetti.Resolution
public import PeriodDeligneModification

@[expose] public section

/-! # The two term scheme diagram of a closed pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePairs
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneCanonical DeligneSubdiagram DeligneNatural
open DeligneLine (G edge)
open scoped Schemes
variable {X Y Z W:Space} (i:Y⟶X)

theorem endpoints {a b:G.Node} (e:G.Edge a b) : a=0 ∧ b=1 := by
  have h := G.order a b e
  rw [DeligneLine.level,DeligneLine.level] at h
  have t : b.val<2 := b.isLt
  exact ⟨Fin.ext (show a.val=0 by omega),Fin.ext (show b.val=1 by omega)⟩

abbrev nodes (X Y:Space) (j:G.Node) := if j.val=0 then X else Y
abbrev objects : Objects G where
  X := nodes X Y
  f a b e := by
    have ha := (endpoints e).1
    have hb := (endpoints e).2
    subst a;subst b;exact i

theorem cancel : Cancel (objects i) := by
  intro a b
  refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun d _ => ?_
  have h : (1:G.Node)=0 := (endpoints e).2.symm.trans (endpoints d).1
  exact (one_ne_zero h).elim

abbrev mark (i:Y⟶X) : Set (DeligneCech.points X) := range (along i)
abbrev pair := Cycles.Transport.pair (mark i)
abbrev space := system (objects i)
abbrev dest := DeligneLineBetti.dest (space i)

theorem resolves [IsClosedImmersion i.left] (k:ℕ) :
    Hyperdescent.Pair.Resolves (space i) (mark i) (dest i) k :=
  DeligneLineBetti.resolves _ (Schemes.closed_embedding i).isEmbedding (cancel i).system k

variable [Pure X] [Pure Y]
theorem pure (j:G.Node) : Pure ((objects i).X j) := by
  fin_cases j
  · exact (inferInstance:Pure X)
  exact (inferInstance:Pure Y)

omit [Pure X] [Pure Y] in
def layout {m:ℕ} (S:Cover X m) (T:Cover Y m)
    (h:∀r,MapsTo i.left (T.chart r).support (S.chart r).support) : (objects i).Layout m where
  C := Fin.cases S (fun j => (Fin.eq_zero j).symm ▸ T)
  maps a b e := by
    obtain ⟨rfl,rfl⟩ := endpoints e
    exact h

theorem covers : (objects i).HasLayouts := by
  obtain ⟨n,C,D,h⟩ := PureActions.compatible i
  exact ⟨n,⟨layout i D C h⟩⟩

variable [IsClosedImmersion i.left]
omit [Pure X] [IsClosedImmersion i.left] in
theorem smooth : Smooth (i ≫ structureMap X).left := by
  rw [PureActions.point_unique (i ≫ structureMap X) (structureMap Y)]
  infer_instance
attribute [local instance] pure smooth

omit [Pure Y] in
theorem finite (k:ℕ) : Module.Finite ℤ (RelativeBetti.HZ (pair i) k) :=
  DeligneCech.finite (structureMap X) (b:=i) rfl k

def resolution (k:ℕ) : Resolution (mark i) k where
  G := G
  B := objects i
  h := cancel i
  defined := DeligneRational.shape _
  f := dest i
  resolves := resolves i k
  has := covers i

def mixed (k:ℕ) : DeligneGeometry.Mixed (RelativeBetti.lattice (pair i) k) :=
  letI := finite i k
  (resolution i k).mixed

end SharpPeriods.DelignePairs


end

/-! ## Filtered comparison along arbitrary regular maps of pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePairs
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneCanonical DeligneSubdiagram DeligneNatural
open DeligneLine (G edge)
open scoped Schemes
variable {X Y Z W:Space} (i:Y⟶X)

variable (j:W⟶Z) (f:Z⟶X) (g:W⟶Y) (q:g ≫ i=j ≫ f)

def motion : Motion (Faces.identity G) (objects i) (objects j) where
  g := Fin.cases f (fun b => (Fin.eq_zero b).symm ▸ g)
  comm a b e := by
    obtain ⟨rfl,rfl⟩ := endpoints e
    exact q

include q in
theorem carries : MapsTo (along f) (mark j) (mark i) := by
  rintro _ ⟨x,rfl⟩
  refine ⟨x ≫ g,?_⟩
  change (x ≫ g) ≫ i=(x ≫ j) ≫ f
  rw [Category.assoc,Category.assoc,q]

def arrow : pair j ⟶ pair i := DeligneExcision.move (continuousMap f) (carries i j f g q)

variable [Pure X] [Pure Y] [Pure Z] [Pure W] [IsClosedImmersion i.left] [IsClosedImmersion j.left]
def morphism (k:ℕ) : (resolution i k).Morphism (resolution j k) (arrow i j f g q) where
  faces := Faces.identity _
  map := motion i j f g q
  over' a e := by
    have t : a=(0:G.Node) := Fin.ext ((DeligneLine.level a).symm.trans e)
    subst a;rfl

theorem natural (k:ℕ) : (mixed i k).Maps (mixed j k) (RelativeBetti.pull k (arrow i j f g q)) := by
  have := finite i k
  have := finite j k
  exact (morphism i j f g q k).maps

theorem strict (k:ℕ) (l:ℤ) :
    ((mixed i k).F l).map (RelativeBetti.pull k (arrow i j f g q))=
      (mixed j k).F l ⊓ (RelativeBetti.pull k (arrow i j f g q)).range ∧
    ((mixed i k).W l).map (RelativeBetti.pull k (arrow i j f g q))=
      (mixed j k).W l ⊓ (RelativeBetti.pull k (arrow i j f g q)).range :=
  (natural i j f g q k).strict l

end SharpPeriods.DelignePairs


end

/-! ## Independence of choices and strict functoriality for all closed pairs with pure terms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePairs
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open DeligneLayouts DeligneTerms DeligneCanonical DeligneSubdiagram DeligneNatural
open DeligneLine (G edge)
open scoped Schemes
variable {X Y Z W:Space} (i:Y⟶X)

variable [Pure X] [Pure Y] [IsClosedImmersion i.left]
attribute [local instance] pure finite
theorem computes (k:ℕ) {m:ℕ} {L:(objects i).Layout m} (A:SchemesAt L) (E:Frames A) :
    mixed i k=DeligneTerms.mixed A (cancel i) (DeligneRational.shape 1) E (resolves i k) :=
  (resolution i k).computes A E

theorem determines (k:ℕ) : ∃!t,DeligneCanonical.Canonical (cancel i) (DeligneRational.shape 1) (resolves i k) t :=
  DeligneCanonical.determines _ _ _ (covers i)

structure Claims : Prop where
  intrinsic : ∀{X Y:Space}(i:Y⟶X) [Pure X] [Pure Y] [IsClosedImmersion i.left] (k:ℕ),
    ∃!t,DeligneCanonical.Canonical (cancel i) (DeligneRational.shape 1) (resolves i k) t
  strict : ∀{X Y Z W:Space} (i:Y⟶X) (j:W⟶Z) (f:Z⟶X) (g:W⟶Y) (q:g ≫ i=j ≫ f)
    [Pure X] [Pure Y] [Pure Z] [Pure W] [IsClosedImmersion i.left] [IsClosedImmersion j.left]
    (k:ℕ) (l:ℤ),
    ((mixed i k).F l).map (RelativeBetti.pull k (arrow i j f g q))=
      (mixed j k).F l ⊓ (RelativeBetti.pull k (arrow i j f g q)).range ∧
    ((mixed i k).W l).map (RelativeBetti.pull k (arrow i j f g q))=
      (mixed j k).W l ⊓ (RelativeBetti.pull k (arrow i j f g q)).range
theorem verified : Claims := ⟨@determines,@strict⟩

end SharpPeriods.DelignePairs
