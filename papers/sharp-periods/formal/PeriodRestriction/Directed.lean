module

public import PeriodRestriction.Restriction
public import PeriodLocalPeriods.Intrinsic

@[expose] public section

/-!
# Local cohomological equality on a common affine neighborhood
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## The affine neighborhood system -/

section Site

attribute [local irreducible] CoverIndependence.compare CoverMap.change Schemes.Regions.covering Embeddings.generators

namespace LocalClass

variable {S X Y : Space} (p : X ⟶ S) (f : Y ⟶ X)

/-- An affine open neighborhood with an arbitrary presentation
of the pulled-back family. -/
structure Site where
  patch : Patch S
  [opened : IsOpenImmersion patch.enter.left]
  atlas : Atlas p f patch

attribute [instance] Site.opened

variable {p f} {k : ℕ}

namespace Site

variable (A B C : Site p f)

abbrev Classes := A.atlas.Classes

def openSet : TopologicalSpace.Opens S.left := ⟨range A.patch.enter.left,IsOpenImmersion.isOpen_range _⟩

instance : Preorder (Site p f) := Preorder.lift openSet

abbrev rep (z : A.Classes k) : Representative p f k := ⟨A.patch,A.atlas,z⟩

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion f.left]

def atPoint (x : S.left) (hx : x ∈ A.openSet) (z : A.Classes k) : Germ p f k x := (A.rep z).germ x hx

variable {A B C} (h : B ≤ A)

def arrow : B.patch.Map A.patch := B.patch.submap A.patch h

def res (k : ℕ) : A.Classes k →ₛₗ[(arrow h).hom.toRingHom] B.Classes k := (arrow h).pull A.atlas B.atlas k

theorem self (z : A.Classes k) : res le_rfl k z = z := by
  rw [res,Subsingleton.elim (arrow (le_refl A)) (Patch.Map.id A.patch),Patch.Map.pull_id]

theorem twice (g : C ≤ B) (z : A.Classes k) : res g k (res h k z) = res (g.trans h) k z := by
  unfold res
  rw [Patch.Map.pull_comp,Subsingleton.elim ((arrow g).comp (arrow h)) (arrow (g.trans h))]

theorem respects (z : A.Classes k) (x : S.left) (hx : x ∈ B.openSet) :
    B.atPoint x hx (res h k z) = A.atPoint x (h hx) z := by
  let a := A.rep z
  let b := a.restrict (arrow h) B.atlas.coordinates
  have he : (A.rep z).germ x (h hx) = b.germ x hx := Representative.step (.patch a (arrow h) _) _ _
  have hd : b.germ x hx = (B.rep (res h k z)).germ x hx := Representative.step (.chart b B.atlas) _ _
  exact (he.trans hd).symm

theorem below [LocallyOfFiniteType S.hom] [QuasiCompact p.left] (x : S.left)
    (V : TopologicalSpace.Opens S.left) (hx : x ∈ V) : ∃ T : Site p f, x ∈ T.openSet ∧ T.openSet ≤ V := by
  obtain ⟨U,ho,hu,hv⟩ := affine_near x V hx
  let _ := ho
  exact ⟨⟨U,Classical.choice (exists_atlas p f U)⟩,hu,hv⟩

end Site

namespace Representative

abbrev site (a : Representative p f k) : Site p f := ⟨a.patch,a.chart⟩

end Representative

end LocalClass

end Site

/-! ## Equality after a single restriction -/

section Colimit

attribute [local irreducible] CoverIndependence.compare CoverMap.change Schemes.Regions.covering Embeddings.generators

namespace LocalClass

open Site

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {x : S.left}

/-- Equality after a single common restriction through the
scheme point. -/
def CommonAt (a b : At p f k x) := ∃ T : Site p f, x ∈ T.openSet ∧ ∃ (h : T ≤ a.val.site) (g : T ≤ b.val.site),
  res h k a.val.z = res g k b.val.z

variable {a b c : At p f k x}

omit [LocallyOfFiniteType S.hom] [QuasiCompact p.left] in
theorem CommonAt.symm (h : CommonAt a b) : CommonAt b a := by
  obtain ⟨T,hx,i,j,e⟩ := h
  exact ⟨T,hx,j,i,e.symm⟩

theorem CommonAt.trans (h : CommonAt a b) (g : CommonAt b c) : CommonAt a c := by
  obtain ⟨T,hx,i,j,e⟩ := h
  obtain ⟨R,hy,i',j',d⟩ := g
  obtain ⟨V,hv,hz⟩ := Site.below (p := p) (f := f) x (T.openSet ⊓ R.openSet) ⟨hx,hy⟩
  have u : V ≤ T := hz.trans inf_le_left
  have v : V ≤ R := hz.trans inf_le_right
  refine ⟨V,hv,u.trans i,v.trans j',?_⟩
  exact ((twice i u a.val.z).symm.trans ((congrArg (res u k) e).trans (twice j u b.val.z))).trans
    ((twice i' v b.val.z).symm.trans ((congrArg (res v k) d).trans (twice j' v c.val.z)))

omit [LocallyOfFiniteType S.hom] [QuasiCompact p.left] in
theorem Representative.Step.res {a b : Representative p f k} (h : a.Step b) :
    ∃ g : b.site ≤ a.site, Site.res g k a.z = b.z := by
  cases h with
  | chart T =>
    have i : (a.change T).site ≤ a.site := le_refl a.openSet
    refine ⟨i,?_⟩
    have he := (Patch.Map.id a.patch).pull_target a.chart a.chart T a.z
    rw [Patch.Map.pull_id] at he
    unfold Site.res
    rw [Subsingleton.elim (arrow i) (Patch.Map.id a.patch)]
    exact he.symm
  | patch g E =>
    have i : (a.restrict g E).site ≤ a.site := within a g E
    refine ⟨i,?_⟩
    unfold Site.res
    rw [Subsingleton.elim (arrow i) g]
    exact g.pull_atlas a.chart a.z E

/-- The equivalence closure defining the stalk is exactly
ordinary equality in the intrinsic cohomology of one
common affine neighborhood. -/
theorem equal_iff : a.val.germ x a.2 = b.val.germ x b.2 ↔ CommonAt a b := by
  constructor
  · intro he
    have h : Relation.EqvGen (Adjacent p f k x) a b := Quot.eqvGen_exact he
    clear he
    induction h with
    | rel a b h =>
      obtain ⟨i,hi⟩ := Representative.Step.res h
      exact ⟨b.val.site,b.2,i,le_rfl,hi.trans (self (A := b.val.site) b.val.z).symm⟩
    | refl a => exact ⟨a.val.site,a.2,le_rfl,le_rfl,rfl⟩
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ i j => exact i.trans j
  rintro ⟨T,hx,i,j,he⟩
  exact (respects i a.val.z x hx).symm.trans ((congrArg (T.atPoint x hx) he).trans (respects j b.val.z x hx))

theorem same_iff {A B : Site p f} (ha : x ∈ A.openSet) (hb : x ∈ B.openSet) (z : A.Classes k) (w : B.Classes k) :
    A.atPoint x ha z = B.atPoint x hb w ↔ ∃ T : Site p f, x ∈ T.openSet ∧
      ∃ (i : T ≤ A) (j : T ≤ B), Site.res i k z = Site.res j k w :=
  equal_iff (a := ⟨A.rep z,ha⟩) (b := ⟨B.rep w,hb⟩)

end LocalClass

end Colimit

/-! ## Equality with the locally agreeing period language -/

section Labels

attribute [local irreducible] CoverIndependence.compare CoverMap.change Schemes.Regions.covering Embeddings.generators

namespace LocalClass

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {k : ℕ}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {I : Type} (A : Sections p f k I) [∀ i, IsOpenImmersion (A.patch i).enter.left]

theorem agrees_of_compatible (hc : Compatible A) : A.LocalAgreement := by
  intro i j _ s t he
  let u := (A.patch i).base s
  let x := origin u
  have hi : x ∈ (rep A i).domain := ⟨origin s,rfl⟩
  have hj : x ∈ (rep A j).domain := ⟨origin t,congrArg origin he.symm⟩
  obtain ⟨_,_,h⟩ := hc i j ⟨hi,hj⟩
  obtain ⟨T,hx,a,b,e⟩ := (equal_iff (a := ⟨rep A i,hi⟩) (b := ⟨rep A j,hj⟩)).mp h
  obtain ⟨v,hv⟩ := (origin_mem T.patch.enter u).mpr hx
  let g : T.patch.Map (A.patch i) := Site.arrow a
  let l : T.patch.Map (A.patch j) := Site.arrow b
  let E := T.atlas.coordinates
  refine ⟨T.patch,T.opened,g,l,v,E,along_inj _ ((g.parameter_eq v).trans hv),
    along_inj _ ((l.parameter_eq v).trans (hv.trans he)),?_⟩
  let P := l.atlas (A.atlas j) E
  change g.pull (A.atlas i) T.atlas k (A.sectionAt i) = l.pull (A.atlas j) T.atlas k (A.sectionAt j) at e
  have h' := congrArg (T.atlas.change P k) e
  rw [Patch.Map.pull_target,Patch.Map.pull_target,show P = l.atlas (A.atlas j) E from rfl,
    Patch.Map.pull_atlas,g.pull_eq _ _ _ E] at h'
  exact h'

/-- A family of local classes represents one Zariski
section exactly when it agrees algebraically near all
common complex points. -/
theorem algebraic_gluing_iff : A.LocalAgreement ↔ ∃! z : Section p f k (domain A), Covers z A :=
  ⟨section_of_agreement A,fun ⟨_,h,_⟩ => agrees_of_compatible A h.germs⟩

/-- Equality of graded languages, including both prices. -/
theorem generated_eq (J : ℕ → ℕ) : Generated J = LocalPeriods.Generated J := by
  funext n X F D
  apply propext
  refine ⟨?_,extends_local⟩
  intro h
  cases h with
  | graph _ hz Z => exact .graph Z (agrees_of_compatible _ hz.germs)

end LocalClass

end Labels
end SharpPeriods.LocalPeriods
