module

public import PeriodLocalPeriods.Value
public import Mathlib.Topology.Sheaves.LocalPredicate

@[expose] public section

/-!
# The Zariski sheaf of local algebraic period classes
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## The germs of local algebraic cohomology classes -/

section Objects

namespace LocalClass

variable {S X Y : Space} (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ)

/-- An algebraic class on an actual affine open of the base. -/
structure Representative where
  patch : Patch S
  [opened : IsOpenImmersion patch.enter.left]
  chart : Atlas p f patch
  z : chart.Classes k

attribute [instance] Representative.opened

variable {p f k}
namespace Representative

variable (a : Representative p f k)

def domain : Set S.left := range a.patch.enter.left

theorem isOpen : IsOpen a.domain := IsOpenImmersion.isOpen_range _

def openSet : TopologicalSpace.Opens S.left := ⟨a.domain,a.isOpen⟩

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

def change (T : Atlas p f a.patch) : Representative p f k :=
  ⟨a.patch,T,a.chart.change T k a.z⟩

def restrict {V : Patch S} [IsOpenImmersion V.enter.left] (g : V.Map a.patch) (E : AffineRings.Affine V.ring) :
    Representative p f k := ⟨V,g.atlas a.chart E,g.change a.chart E k a.z⟩

/-- Elementary identifications in the colimit of the
relative completed cohomologies over open neighborhoods. -/
inductive Step : Representative p f k → Representative p f k → Prop
  | chart (a : Representative p f k) (T : Atlas p f a.patch) : Step a (a.change T)
  | patch (a : Representative p f k) {V : Patch S} [IsOpenImmersion V.enter.left]
    (g : V.Map a.patch) (E : AffineRings.Affine V.ring) : Step a (a.restrict g E)

end Representative

variable (p f k) [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] (x : S.left)

abbrev At := {a : Representative p f k // x ∈ a.domain}

def Adjacent (a b : At p f k x) := Representative.Step a.val b.val

/-- This quotient takes the equivalence closure, so it allows
any finite chain of regular restrictions and chart changes. -/
def Germ := Quot (Adjacent p f k x)

variable {p f k x}

def Representative.germ (a : Representative p f k) (x : S.left) (h : x ∈ a.domain) : Germ p f k x :=
  Quot.mk _ ⟨a,h⟩

theorem Representative.step {a b : Representative p f k} (h : a.Step b) (ha : x ∈ a.domain) (hb : x ∈ b.domain) :
    a.germ x ha = b.germ x hb := Quot.sound h

end LocalClass

end Objects

/-! ## Evaluation on categorical fibers -/

section Pairing

namespace LocalClass.Representative

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  (a : Representative p f k) (s : Point S)

omit [LocallyOfFiniteType S.hom] in
theorem exists_lift (h : origin s ∈ a.domain) : ∃ t, a.patch.base t = s := (origin_mem _ s).mpr h

def read (h : origin s ∈ a.domain) : Dual p f k s :=
  (a.exists_lift s h).choose_spec ▸ a.chart.value a.z (a.exists_lift s h).choose

theorem reads (h : origin s ∈ a.domain) (t : a.patch.parameter) (he : a.patch.base t = s) :
    HEq (a.read s h) (a.chart.value a.z t) := by
  refine (eqRec_heq (φ := Dual p f k) (a.exists_lift s h).choose_spec _).trans ?_
  have ht := along_inj a.patch.enter ((a.exists_lift s h).choose_spec.trans he.symm)
  exact congr_arg_heq (a.chart.value a.z) ht

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {a}

theorem respects {b : Representative p f k} (h : a.Step b) (ha : origin s ∈ a.domain) (hb : origin s ∈ b.domain) :
    a.read s ha = b.read s hb := by
  cases h with
  | chart T =>
    obtain ⟨t,ht⟩ := a.exists_lift s ha
    apply eq_of_heq
    exact (a.reads s ha t ht).trans ((heq_of_eq (a.chart.reads T a.z t).symm).trans
      ((a.change T).reads s hb t ht).symm)
  | patch g E =>
    obtain ⟨t,ht⟩ := (a.restrict g E).exists_lift s hb
    apply eq_of_heq
    exact (a.reads s ha (g.parameter t) ((g.parameter_eq t).trans ht)).trans
      ((g.equal a.chart E a.z t).symm.trans ((a.restrict g E).reads s hb t ht).symm)

end LocalClass.Representative

namespace LocalClass

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

/-- An algebraic germ at the underlying closed point acts
on the Betti homology of the categorical scheme fiber. -/
def pairing (s : Point S) : Germ p f k (origin s) → Dual p f k s :=
  Quot.lift (fun x => x.val.read s x.property) (fun a b h => Representative.respects s h a.2 b.2)

theorem evaluates (a : Representative p f k) (t : a.patch.parameter) (h : origin (a.patch.base t) ∈ a.domain) :
    pairing p f k (a.patch.base t) (a.germ _ h) = a.chart.value a.z t := eq_of_heq (a.reads _ h t rfl)

end LocalClass

end Pairing

/-! ## The Zariski sheaf of locally represented classes -/

section Sheaf

namespace LocalClass

open TopologicalSpace Opposite

variable {S X Y : Space} (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ)
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

/-- The presheaf condition of being represented on this open
by one completed relative algebraic cohomology class. -/
def represented : TopCat.PrelocalPredicate (X := TopCat.of S.left) (Germ p f k) where
  pred {V} z := ∃ a : Representative p f k, ∀ x : V, ∃ h : x.val ∈ a.domain, z x = a.germ x.val h
  res i _ h := by
    obtain ⟨a,ha⟩ := h
    exact ⟨a,fun x => ha (i x)⟩

/-- The Zariski sheaf of locally represented classes.
Mathlib sheafifies the local predicate on dependent functions. -/
def sheaf := TopCat.subsheafToTypes (represented p f k).sheafify

abbrev Section (V : Opens S.left) := {z : ∀ x : V, Germ p f k x.val // (represented p f k).sheafify.pred z}

theorem section_eq (V : Opens S.left) : Section p f k V = (sheaf p f k).1.obj (op V) := rfl

variable {p f k} {V : Opens S.left}

def Representative.asSection (a : Representative p f k) : Section p f k a.openSet :=
  ⟨fun x => a.germ x x.2,TopCat.PrelocalPredicate.sheafifyOf ⟨a,fun x => ⟨x.2,rfl⟩⟩⟩

theorem local_section (z : Section p f k V) (x : V) :
    ∃ W : Opens S.left, x.val ∈ W ∧ ∃ (h : W ≤ V) (a : Representative p f k),
      ∀ y : W, ∃ hy : y.val ∈ a.domain, z.val ⟨y,h y.2⟩ = a.germ y.val hy := by
  obtain ⟨W,hw,i,a,ha⟩ := z.property x
  exact ⟨W,hw,i.le,a,ha⟩

end LocalClass

end Sheaf

/-! ## Representatives on actual affine neighborhoods -/

section Open

namespace LocalClass

open TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (x : S.left) (W : Opens S.left)

/-- Affine neighborhoods can be chosen at arbitrary scheme
points, including nonclosed points. -/
theorem affine_near (hx : x ∈ W) :
    ∃ U : Patch S, IsOpenImmersion U.enter.left ∧ x ∈ range U.enter.left ∧ range U.enter.left ⊆ W := by
  obtain ⟨_,⟨V,hV,rfl⟩,hv,hs⟩ := S.left.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  let C := Chart.fromOpen V hV
  have hc : x ∈ C.support := (Chart.support_open_eq V hV).superset hv
  obtain ⟨b,hb⟩ := hc
  let q : PrimeSpectrum C.ring := b
  let _ : Nontrivial C.ring := ⟨⟨1,0,fun he => q.asIdeal.one_notMem (he.symm ▸ q.asIdeal.zero_mem)⟩⟩
  let U : Patch S := ⟨C.ring,C.enter⟩
  exact ⟨U,C.opened,⟨b,hb⟩,(Chart.support_open_eq V hV).subset.trans hs⟩

variable {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ} [LocallyOfFiniteType p.left] [IsSeparated p.left]
  [IsClosedImmersion f.left] {V : Opens S.left} (z : Section p f k V)

def Presents (a : Representative p f k) := ∃ h : a.openSet ≤ V,
  ∀ y (hy : y ∈ a.domain), z.val ⟨y,h hy⟩ = a.germ y hy

theorem neighborhood (y : V) : ∃ a : Representative p f k, y.val ∈ a.domain ∧ Presents z a := by
  obtain ⟨R,hr,hv,c,hc⟩ := local_section z y
  obtain ⟨U,ho,hu,hs⟩ := affine_near y.val R hr
  let _ := ho
  let g := U.submap c.patch (fun t ht => (hc ⟨t,hs ht⟩).choose)
  let a := c.restrict g (AffineRings.affine U.ring)
  refine ⟨a,hu,fun _ h => hv (hs h),fun t ht => ?_⟩
  obtain ⟨h,he⟩ := hc ⟨t,hs ht⟩
  exact he.trans (Representative.step (.patch c g _) h ht)

theorem presentation (hv : IsCompact (V : Set S.left)) :
    ∃ (I : Type) (_ : Fintype I) (A : I → Representative p f k),
      (∀ i, Presents z (A i)) ∧ (∀ x ∈ V, ∃ i, x ∈ (A i).domain) := by
  choose a ha he using neighborhood z
  obtain ⟨F,hF⟩ := hv.elim_finite_subcover (fun x : V => (a x).domain) (fun x => (a x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,ha ⟨x,hx⟩⟩)
  refine ⟨↥F,inferInstance,fun i => a i.val,fun i => he _,fun x hx => ?_⟩
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp (hF hx)
  exact ⟨⟨y,hy⟩,he⟩

end LocalClass

end Open

/-! ## Equality of germs extends to a neighborhood -/

section Equal

open TopologicalSpace
namespace LocalClass

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ} [LocallyOfFiniteType p.left]
  [IsSeparated p.left] [IsClosedImmersion f.left] {x : S.left}

def EqualNear (a b : At p f k x) := ∃ U : Opens S.left, x ∈ U ∧
  ∀ y ∈ U, ∀ ha hb, a.val.germ y ha = b.val.germ y hb

theorem spreads {a b : At p f k x} (he : a.val.germ x a.2 = b.val.germ x b.2) : EqualNear a b := by
  have h : Relation.EqvGen (Adjacent p f k x) a b := Quot.eqvGen_exact he
  clear he
  induction h with
  | rel a b h => exact ⟨⊤,mem_univ _,fun _ _ ha hb => Representative.step h ha hb⟩
  | refl a => exact ⟨⊤,mem_univ _,fun _ _ _ _ => rfl⟩
  | symm a b h hi =>
    obtain ⟨U,hu,hU⟩ := hi
    exact ⟨U,hu,fun y hy ha hb => (hU y hy hb ha).symm⟩
  | trans a b c h₁ h₂ i₁ i₂ =>
    obtain ⟨U,hu,hU⟩ := i₁
    obtain ⟨V,hv,hV⟩ := i₂
    exact ⟨(U ⊓ V) ⊓ b.val.openSet,⟨⟨hu,hv⟩,b.2⟩,
      fun y hy ha hc => (hU y hy.1.1 ha hy.2).trans (hV y hy.1.2 hy.2 hc)⟩

variable (p f k x)

theorem section_near {U V : Opens S.left} (a : Section p f k U) (b : Section p f k V)
    (hx : x ∈ U) (hy : x ∈ V) (he : a.val ⟨x,hx⟩ = b.val ⟨x,hy⟩) :
    ∃ (Z : Opens S.left) (_ : x ∈ Z) (i : Z ≤ U) (j : Z ≤ V), ∀ y : Z, a.val ⟨y,i y.2⟩ = b.val ⟨y,j y.2⟩ := by
  obtain ⟨R,hr,hu,A,ha'⟩ := local_section a ⟨x,hx⟩
  obtain ⟨T,ht,hv,B,hb'⟩ := local_section b ⟨x,hy⟩
  obtain ⟨hA,eA⟩ := ha' ⟨x,hr⟩
  obtain ⟨hB,eB⟩ := hb' ⟨x,ht⟩
  obtain ⟨Q,hq,hh⟩ := spreads (a := ⟨A,hA⟩) (b := ⟨B,hB⟩) (eA.symm.trans (he.trans eB))
  let Z := (R ⊓ T) ⊓ Q
  have hi : Z ≤ U := fun y hy => hu hy.1.1
  have hj : Z ≤ V := fun y hy => hv hy.1.2
  refine ⟨Z,⟨⟨hr,ht⟩,hq⟩,hi,hj,fun y => ?_⟩
  obtain ⟨h₁,e₁⟩ := ha' ⟨y.val,y.2.1.1⟩
  obtain ⟨h₂,e₂⟩ := hb' ⟨y.val,y.2.1.2⟩
  exact (e₁.trans (hh y.val y.2.2 h₁ h₂)).trans e₂.symm

end LocalClass

end Equal

/-! ## The stalk as a colimit over neighborhoods -/

section Stalk

open TopologicalSpace Opposite CategoryTheory.Limits
namespace LocalClass

variable {S X Y : Space} (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ) [LocallyOfFiniteType p.left]
  [IsSeparated p.left] [IsClosedImmersion f.left] (x : S.left)

/-- Use the usual stalk colimit with neighborhoods in the
small universe and the type of representatives in the next. -/
abbrev neighborhoods := (OpenNhds.inclusion x).op ⋙ (sheaf p f k).1

def evaluation : Cocone (neighborhoods p f k x) where
  pt := Germ p f k x
  ι := { app W := ↾fun z => z.1 ⟨x,(unop W).2⟩ }

def toGerm : colimit (neighborhoods p f k x) ⟶ Germ p f k x :=
  colimit.desc _ (evaluation p f k x)

theorem evaluated (U : OpenNhds x) (a : Section p f k U.1) :
    toGerm p f k x (colimit.ι (neighborhoods p f k x) (op U) a) = a.val ⟨x,U.2⟩ :=
  ConcreteCategory.congr_hom (colimit.ι_desc (evaluation p f k x) (op U)) a

theorem finds (g : colimit (neighborhoods p f k x)) :
    ∃ (U : OpenNhds x) (a : Section p f k U.1), colimit.ι (neighborhoods p f k x) (op U) a = g := by
  obtain ⟨U,a,ha⟩ := Types.jointly_surjective' g
  exact ⟨U.unop,a,ha⟩

theorem stalk_bijective : Function.Bijective (toGerm p f k x) := by
  constructor
  · intro a b he
    obtain ⟨U,g,rfl⟩ := finds p f k x a
    obtain ⟨V,h,rfl⟩ := finds p f k x b
    rw [evaluated,evaluated] at he
    obtain ⟨Z,hZ,i,j,hg⟩ := section_near p f k x g h U.2 V.2 he
    let W : OpenNhds x := ⟨Z,hZ⟩
    let a : W ⟶ U := homOfLE i
    let b : W ⟶ V := homOfLE j
    let F := neighborhoods p f k x
    have hh : F.map a.op g = F.map b.op h := Subtype.ext (funext hg)
    exact (ConcreteCategory.congr_hom (colimit.w F a.op) g).symm.trans
      ((congrArg (colimit.ι F (op W)) hh).trans (ConcreteCategory.congr_hom (colimit.w F b.op) h))
  intro g
  induction g using Quot.inductionOn with
  | h a =>
    let U : OpenNhds x := ⟨a.val.openSet,a.2⟩
    exact ⟨colimit.ι (neighborhoods p f k x) (op U) a.val.asSection,evaluated p f k x U a.val.asSection⟩

end LocalClass

end Stalk

/-! ## Agreement with the intrinsic integration functional -/

section Periods

open TopologicalSpace
namespace LocalClass

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V : Opens S.left} (z : Section p f k V)

/-- The functional of a sheaf section, extended by zero
outside the domain of that section. -/
def values : Values p f k := fun s =>
  if h : origin s ∈ V then pairing p f k s (z.val ⟨origin s,h⟩) else 0

theorem value {a : Representative p f k} (ha : Presents z a) (t : a.patch.parameter) :
    values z (a.patch.base t) = a.chart.value a.z t := by
  obtain ⟨h,he⟩ := ha
  have hx : origin (a.patch.base t) ∈ a.domain := ⟨origin t,rfl⟩
  rw [values,dite_eq_left (h hx),he _ hx]
  exact evaluates _ _ _ _ _ _

variable {I : Type} (A : Sections p f k I) [∀ i, IsOpenImmersion (A.patch i).enter.left]

def rep (i : I) : Representative p f k := ⟨A.patch i,A.atlas i,A.sectionAt i⟩

def Covers := (∀ i, Presents z (rep A i)) ∧ ∀ x ∈ V, ∃ i, x ∈ (rep A i).domain

theorem represented_by (hv : IsCompact (V : Set S.left)) :
    ∃ (J : Type) (_ : Fintype J) (B : Sections p f k J) (op : ∀ i, IsOpenImmersion (B.patch i).enter.left),
      letI := op
      Covers z B := by
  obtain ⟨J,hJ,B,hB,he⟩ := presentation z hv
  let T : Sections p f k J := ⟨fun i => (B i).patch,fun i => (B i).chart,fun i => (B i).z⟩
  exact ⟨J,hJ,T,fun i => (B i).opened,hB,he⟩

variable {z A}

theorem Covers.agrees (h : Covers z A) : A.Matches (values z) := fun i t => value z (h.1 i) t

theorem Covers.compatible (h : Covers z A) : A.Compatible := A.invariant h.agrees

omit [LocallyOfFiniteType S.hom] in
theorem Covers.support (h : Covers z A) : A.support = origin ⁻¹' (V : Set S.left) := by
  ext s
  rw [A.supported]
  constructor
  · rintro ⟨i,t,rfl⟩
    exact (h.1 i).choose ⟨origin t,rfl⟩
  intro hs
  obtain ⟨i,hi⟩ := h.2 _ hs
  exact ⟨i,(rep A i).exists_lift s hi⟩

theorem Covers.eq_values (h : Covers z A) : A.values = values z := by
  funext s
  by_cases hs : s ∈ A.support
  · exact A.unique (A.local_eq h.compatible) h.agrees s hs
  have hh : origin s ∉ V := fun hv => hs (h.support.superset hv)
  rw [Sections.values,dite_eq_right hs,values,dite_eq_right hh]

end LocalClass

end Periods
end SharpPeriods.LocalPeriods
