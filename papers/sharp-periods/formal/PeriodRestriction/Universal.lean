module

public import PeriodRestriction.Directed

@[expose] public section

/-!
# Sheafification of intrinsic algebraic cohomology on the affine basis
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Maps from affine presentations into an arbitrary sheaf -/

section Functors

namespace LocalClass

open TopologicalSpace Opposite

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ) (F : TopCat.Sheaf (Type 1) S.left)

namespace Universal

abbrev on (V : Opens S.left) := F.1.obj (op V)

def res {U V : Opens S.left} (i : U ≤ V) (a : on F V) : on F U := F.1.map (homOfLE i).op a

omit [LocallyOfFiniteType S.hom] in
theorem trans {U V W : Opens S.left} (i : U ≤ V) (j : V ≤ W) (a : on F W) :
    res F i (res F j a) = res F (i.trans j) a :=
  (ConcreteCategory.congr_hom (F.1.map_comp (homOfLE j).op (homOfLE i).op) a).symm

omit [LocallyOfFiniteType S.hom] in
theorem self {U : Opens S.left} (a : on F U) : res F le_rfl a = a := ConcreteCategory.congr_hom (F.1.map_id _) a

omit [LocallyOfFiniteType S.hom] in
theorem covers {U : Opens S.left} (T : U → Opens S.left) (h : ∀ x, x.val ∈ T x) : U ≤ iSup T :=
  fun x hx => le_iSup T ⟨x,hx⟩ (h ⟨x,hx⟩)

omit [LocallyOfFiniteType S.hom] in
theorem separated {U : Opens S.left} (a b : on F U)
    (h : ∀ x : U, ∃ (V : Opens S.left) (_ : x.val ∈ V) (i : V ≤ U), res F i a = res F i b) : a = b := by
  choose V hv i hi using h
  exact F.eq_of_locally_eq' V U (fun x => homOfLE (i x)) (covers V hv) a b hi

/-- A restriction-compatible map defined on the affine
completed relative cohomologies. -/
structure Family where
  read : ∀ A : Site p f, A.Classes k → on F A.openSet
  natural : ∀ (A B : Site p f) (i : B ≤ A) (a : A.Classes k), res F i (read A a) = read B (Site.res i k a)

namespace Family

variable {p f k F} (T : Family p f k F) {V : Opens S.left}
  {A B : Site p f} {a : A.Classes k} {b : B.Classes k} {z : Section p f k V}

theorem common (ha : Presents z (A.rep a)) (hb : Presents z (B.rep b)) :
    res F inf_le_left (T.read A a) = res F inf_le_right (T.read B b) := by
  refine separated F _ _ (fun x => ?_)
  have hx : A.atPoint x.val x.2.1 a = B.atPoint x.val x.2.2 b :=
    (ha.choose_spec _ x.2.1).symm.trans (hb.choose_spec _ x.2.2)
  obtain ⟨C,hc,i,j,he⟩ := (same_iff _ _ _ _).mp hx
  refine ⟨C.openSet,hc,le_inf i j,?_⟩
  rw [trans,trans,T.natural A C i,T.natural B C j,he]

end Family
end Universal
end LocalClass

end Functors

/-! ## Gluing over arbitrary opens of the base -/

section Locally

namespace LocalClass.Universal.Family

open TopologicalSpace Opposite

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {F : TopCat.Sheaf (Type 1) S.left} (T : Family p f k F)
  {V W : Opens S.left} (z : Section p f k V)

def Matches (a : on F V) := ∀ (A : Site p f) (u : A.Classes k) (h : Presents z (A.rep u)),
  res F h.choose a = T.read A u

omit [QuasiCompact p.left] in
theorem unique {a b : on F V} (ha : T.Matches z a) (hb : T.Matches z b) : a = b := by
  refine separated F _ _ (fun x => ?_)
  obtain ⟨c,hc,e⟩ := neighborhood z x
  exact ⟨c.openSet,hc,e.choose,(ha c.site c.z e).trans (hb c.site c.z e).symm⟩

theorem lift : ∃! a, T.Matches z a := by
  choose c h e using neighborhood z
  let U := fun x : V => (c x).openSet
  have i (x) : U x ≤ V := (e x).choose
  let w := fun x => T.read (c x).site (c x).z
  obtain ⟨a,ha,_⟩ := F.existsUnique_gluing' U V (fun x => homOfLE (i x)) (covers U h) w
    (fun x y => T.common (A := (c x).site) (B := (c y).site) (e x) (e y))
  have ht : T.Matches z a := by
    intro A u g
    refine separated F _ _ (fun x => ?_)
    let y : V := ⟨x.val,g.choose x.2⟩
    let R := A.openSet ⊓ U y
    have he : res F (i y) a = w y := ha y
    refine ⟨R,⟨x.2,h y⟩,inf_le_left,?_⟩
    calc
      _ = res F (show R ≤ U y from inf_le_right) (res F (i y) a) :=
        (trans F (show R ≤ (A.rep u).openSet from inf_le_left) g.choose a).trans (trans F inf_le_right (i y) a).symm
      _ = _ := by
        rw [he]
        exact (T.common (B := (c y).site) g (e y)).symm
  exact ⟨a,ht,fun _ h' => T.unique z h' ht⟩

def apply := (T.lift z).choose

theorem reads : T.Matches z (T.apply z) := (T.lift z).choose_spec.1

theorem restricts (i : W ≤ V) : res F i (T.apply z) = T.apply (restrict z i) := by
  refine T.unique _ ?_ (T.reads _)
  intro A u h
  have h' : Presents z (A.rep u) := ⟨h.choose.trans i,h.choose_spec⟩
  rw [trans,T.reads z A u h']

end LocalClass.Universal.Family

end Locally

/-! ## The universal extending natural transformation -/

section Universal

namespace LocalClass.Universal

open TopologicalSpace Opposite

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {F : TopCat.Sheaf (Type 1) S.left} (T : Family p f k F)

def Extends (g : (sheaf p f k).1 ⟶ F.1) := ∀ (A : Site p f) (a : A.Classes k),
  g.app (op A.openSet) (A.rep a).asSection = T.read A a

def transformation : (sheaf p f k).1 ⟶ F.1 where
  app _ := ↾fun z => T.apply z
  naturality U V i := by
    apply ConcreteCategory.hom_ext
    intro z
    exact (T.restricts z i.unop.le).symm

theorem extends_family : Extends T (transformation T) := by
  intro A a
  have h : Presents (A.rep a).asSection (A.rep a) := ⟨le_rfl,fun _ _ => rfl⟩
  have ht := T.reads (A.rep a).asSection A a h
  rw [self] at ht
  exact ht

/-- Universal property of the Zariski sheafification
of the relative cohomologies on affine neighborhoods. -/
theorem universal : ∃! g, Extends T g := by
  refine ⟨transformation T,extends_family T,fun g h => ?_⟩
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro z
  refine T.unique z ?_ (T.reads z)
  intro A a ha
  have he : restrict z ha.choose = (A.rep a).asSection := Subtype.ext (funext (fun x => ha.choose_spec _ x.2))
  have hw := ConcreteCategory.congr_hom (g.naturality (homOfLE ha.choose).op) z
  exact hw.symm.trans ((congrArg (g.app (op A.openSet)) he).trans (h A a))

end LocalClass.Universal

end Universal

/-! ## The universal property as a bijection -/

section Equivalence

namespace LocalClass.Universal

open TopologicalSpace Opposite

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ) (F : TopCat.Sheaf (Type 1) S.left)

def restrictFamily (g : (sheaf p f k).1 ⟶ F.1) : Family p f k F where
  read A a := g.app (op A.openSet) (A.rep a).asSection
  natural A B i a := by
    let j : B.openSet ≤ A.openSet := i
    have he : restrict (A.rep a).asSection j = (B.rep (Site.res i k a)).asSection :=
      Subtype.ext (funext (fun x => (Site.respects i a x.val x.2).symm))
    let z : (sheaf p f k).1.obj (op A.openSet) := (A.rep a).asSection
    have hg := ConcreteCategory.congr_hom (g.naturality (homOfLE j).op) z
    have ht := congrArg (g.app (op B.openSet)) he
    exact hg.symm.trans ht

omit [LocallyOfFiniteType S.hom] [QuasiCompact p.left] in
theorem extends_iff (g : (sheaf p f k).1 ⟶ F.1) (T : Family p f k F) :
    Extends T g ↔ restrictFamily p f k F g = T := by
  constructor
  · intro h
    have he : (restrictFamily p f k F g).read = T.read := funext (fun A => funext (h A))
    cases T
    cases he
    rfl
  rintro rfl
  exact fun _ _ => rfl

/-- Restriction to the affine basis is bijective on maps
into any Zariski sheaf of sets. -/
theorem bijective : Function.Bijective (restrictFamily p f k F) := by
  constructor
  · intro g h he
    exact (universal (restrictFamily p f k F h)).unique
      ((extends_iff _ _ _ _ _ _).mpr he) ((extends_iff _ _ _ _ _ _).mpr rfl)
  intro T
  exact ⟨transformation T,(extends_iff _ _ _ _ _ _).mp (extends_family T)⟩

end LocalClass.Universal

end Equivalence
end SharpPeriods.LocalPeriods
