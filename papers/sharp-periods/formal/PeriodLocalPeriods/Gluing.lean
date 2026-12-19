module

public import PeriodLocalPeriods.Germs

@[expose] public section

/-!
# Algebraic gluing over the whole open subscheme
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Agreeing on complex points -/

section Jac

namespace LocalClass

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (a b : Representative p f k)

def equalizer := {x : S.left | ∃ (ha : x ∈ a.domain) (hb : x ∈ b.domain), a.germ x ha = b.germ x hb}

theorem equalizer_open : IsOpen (equalizer a b) := by
  refine isOpen_iff_forall_mem_open.mpr (fun x ⟨ha,hb,h⟩ => ?_)
  obtain ⟨U,hu,he⟩ := spreads (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h
  refine ⟨(U : Set S.left) ∩ a.domain ∩ b.domain,fun y hy => ?_,(U.isOpen.inter a.isOpen).inter b.isOpen,⟨⟨hu,ha⟩,hb⟩⟩
  exact ⟨hy.1.2,hy.2,he y hy.1.1 _ _⟩

variable [LocallyOfFiniteType S.hom]

/-- Equality of germs on all complex points of the overlap
suffices. Its failure locus is locally closed and the base
is Jacobson. -/
theorem closed_suffice (h : ∀ s : Point S, origin s ∈ a.domain ∩ b.domain → origin s ∈ equalizer a b) :
    a.domain ∩ b.domain ⊆ equalizer a b := by
  let _ := LocallyOfFiniteType.jacobsonSpace S.hom
  intro x hx
  by_contra hn
  let D := (a.domain ∩ b.domain) \ equalizer a b
  have hl : IsLocallyClosed D := (a.isOpen.inter b.isOpen).isLocallyClosed.inter (equalizer_open a b).isClosed_compl.isLocallyClosed
  obtain ⟨y,⟨hy,he⟩,hc⟩ := nonempty_inter_closedPoints (show D.Nonempty from ⟨x,hx,hn⟩) hl
  obtain ⟨s,hs⟩ := (Schemes.closedPoints S).surjective ⟨y,hc⟩
  have eqn : origin s = y := congrArg Subtype.val hs
  subst y
  exact he (h s hy)

end LocalClass

end Jac

/-! ## Comparing algebraic germs -/

section Comparison

namespace LocalClass

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left] {I : Type}
  (A : Sections p f k I) [∀ i, IsOpenImmersion (A.patch i).enter.left]

def Compatible := ∀ i j, (rep A i).domain ∩ (rep A j).domain ⊆ equalizer (rep A i) (rep A j)

theorem step_chart {W : Patch S} [IsOpenImmersion W.enter.left] (P Q : Atlas p f W)
    (z : P.Classes k) (w : Q.Classes k) (he : P.change Q k z = w) :
    (⟨W,P,z⟩ : Representative p f k).Step ⟨W,Q,w⟩ := by
  let a : Representative p f k := ⟨W,P,z⟩
  have h := Representative.Step.chart a Q
  unfold Representative.change a at h
  dsimp only at h
  rw [he] at h
  exact h

theorem pullback_equal {i j : I} {W : Patch S} [IsOpenImmersion W.enter.left]
    (g : W.Map (A.patch i)) (h : W.Map (A.patch j)) (E : AffineRings.Affine W.ring)
    (ag : A.Agree i j g h E) {x : S.left}
    (hi : x ∈ (rep A i).domain) (hj : x ∈ (rep A j).domain) (hw : x ∈ range W.enter.left) :
    (rep A i).germ x hi = (rep A j).germ x hj := by
  let a := (rep A i).restrict g E
  let b := (rep A j).restrict h E
  have hab : a.Step b := step_chart (g.atlas (A.atlas i) E) (h.atlas (A.atlas j) E)
    (g.change (A.atlas i) E k (A.sectionAt i)) (h.change (A.atlas j) E k (A.sectionAt j)) ag
  exact (Representative.step (.patch (rep A i) g E) hi hw).trans
    ((Representative.step hab hw hw).trans (Representative.step (.patch (rep A j) h E) hj hw).symm)

theorem compatible [LocallyOfFiniteType S.hom] (ha : A.LocalAgreement) : Compatible A := by
  intro i j
  refine closed_suffice _ _ (fun s ⟨hi,hj⟩ => ?_)
  by_cases he : i = j
  · subst j
    exact ⟨hi,hj,rfl⟩
  obtain ⟨a,ea⟩ := (rep A i).exists_lift s hi
  obtain ⟨b,eb⟩ := (rep A j).exists_lift s hj
  obtain ⟨W,ho,g,h,c,E,hg,_,ag⟩ := ha i j he a b (ea.trans eb.symm)
  let _ := ho
  have hc : W.base c = s := (g.parameter_eq c).symm.trans ((congrArg (A.patch i).base hg).trans ea)
  have hw : origin s ∈ range W.enter.left := ⟨origin c,congrArg origin hc⟩
  exact ⟨hi,hj,pullback_equal A g h E ag hi hj hw⟩

end LocalClass

end Comparison

/-! ## The unique section on the union of the open patches -/

section Sections

open TopologicalSpace
namespace LocalClass

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {I : Type} (A : Sections p f k I) [∀ i, IsOpenImmersion (A.patch i).enter.left]

def domain : Opens S.left := ⟨⋃ i, (rep A i).domain,isOpen_iUnion (fun i => (rep A i).isOpen)⟩

variable {A} {V : Opens S.left} {z w : Section p f k V}

theorem Covers.unique (h : Covers z A) (g : Covers w A) : z = w := by
  apply Subtype.ext
  funext x
  obtain ⟨i,hi⟩ := h.2 x.val x.2
  exact ((h.1 i).choose_spec _ hi).trans ((g.1 i).choose_spec _ hi).symm

theorem Covers.germs (h : Covers z A) : Compatible A := by
  intro i j x hx
  exact ⟨hx.1,hx.2,((h.1 i).choose_spec _ hx.1).symm.trans ((h.1 j).choose_spec _ hx.2)⟩

variable (A)

theorem glue (h : Compatible A) : ∃! z : Section p f k (domain A), Covers z A := by
  have he (x : domain A) : ∃ i, x.val ∈ (rep A i).domain := mem_iUnion.mp x.2
  choose i hi using he
  let z := fun x : domain A => (rep A (i x)).germ x.val (hi x)
  have agree (x : domain A) j (hx : x.val ∈ (rep A j).domain) : z x = (rep A j).germ x.val hx :=
    (h _ j ⟨hi x,hx⟩).choose_spec.choose_spec
  have hu j : (rep A j).openSet ≤ domain A := subset_iUnion (fun i => (rep A i).domain) j
  have hz : (represented p f k).sheafify.pred z :=
    fun x => ⟨(rep A (i x)).openSet,hi x,homOfLE (hu (i x)),rep A (i x),fun y => ⟨y.2,agree ⟨y.val,hu (i x) y.2⟩ (i x) y.2⟩⟩
  have hc : Covers (⟨z,hz⟩ : Section p f k (domain A)) A :=
    ⟨fun j => ⟨hu j,fun y hy => agree ⟨y,hu j hy⟩ j hy⟩,fun _ hx => mem_iUnion.mp hx⟩
  exact ⟨_,hc,fun _ hw => hw.unique hc⟩

theorem glue_iff : Compatible A ↔ ∃! z : Section p f k (domain A), Covers z A :=
  ⟨glue A,fun ⟨_,h,_⟩ => h.germs⟩

/-- Local algebraic agreement on complex points actually
constructs a unique section on the entire scheme open. -/
theorem section_of_agreement [LocallyOfFiniteType S.hom] (h : A.LocalAgreement) :
    ∃! z : Section p f k (domain A), Covers z A := glue A (compatible A h)

end LocalClass

end Sections

/-! ## Algebraic restriction and changes of cover -/

section Restriction

open TopologicalSpace
namespace LocalClass

variable {S X Y : Space} {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {V W : Opens S.left}

def restrict (z : Section p f k V) (i : W ≤ V) : Section p f k W :=
  (sheaf p f k).1.map (homOfLE i).op z

theorem restrict_value [LocallyOfFiniteType S.hom] (z : Section p f k V) (i : W ≤ V)
    (s : Point S) (hs : origin s ∈ W) : values (restrict z i) s = values z s := by
  rw [values,values,dite_eq_left hs,dite_eq_left (i hs)]
  rfl

variable (a : Representative p f k) {U : Patch S} [IsOpenImmersion U.enter.left]
  (g : U.Map a.patch) (E : AffineRings.Affine U.ring)

theorem within : (a.restrict g E).openSet ≤ a.openSet := by
  change range U.enter.left ⊆ range a.patch.enter.left
  rw [← g.overBase]
  exact fun _ ⟨x,h⟩ => ⟨(specMap g.hom).left x,h⟩

/-- The sheaf restriction to an affine subchart is the
actual semilinear base change of the algebraic class. -/
theorem algebraic_restriction : restrict a.asSection (within a g E) = (a.restrict g E).asSection := by
  apply Subtype.ext
  funext x
  exact Representative.step (.patch a g E) (within a g E x.2) x.2

theorem change_of_cover (T : Atlas p f a.patch) :
    a.asSection = (a.change T).asSection := by
  apply Subtype.ext
  funext x
  exact Representative.step (.chart a T) x.2 x.2

end LocalClass

end Restriction
end SharpPeriods.LocalPeriods
