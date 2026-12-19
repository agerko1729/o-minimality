module

public import PeriodRestriction.Operations
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

@[expose] public section

/-!
# Sheaves of intrinsic algebraic classes over the structure sheaf
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## The module of sections over an open subset -/

section Sections

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace LocalClass

open Site TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V : Opens S.left} (z w : Section p f k V)

namespace Site

omit [LocallyOfFiniteType S.hom] [QuasiCompact p.left] in
theorem smaller {A B : Site p f} (i : B ≤ A) {a : A.Classes k} (h : Presents z (A.rep a)) :
    Presents z (B.rep (res i k a)) := by
  obtain ⟨g,hg⟩ := h
  exact ⟨fun _ hx => g (i hx),fun y hy => (hg y (i hy)).trans (respects i a y hy).symm⟩

end Site

theorem nearby (x : V) :
    ∃ (A : Site p f) (_ : x.val ∈ A.openSet) (a b : A.Classes k), Presents z (A.rep a) ∧ Presents w (A.rep b) := by
  obtain ⟨a,ha,hg⟩ := neighborhood z x
  obtain ⟨b,hb,hh⟩ := neighborhood w x
  obtain ⟨A,h,i⟩ := below (p := p) (f := f) x.val (a.openSet ⊓ b.openSet) ⟨ha,hb⟩
  have j : A ≤ a.site := i.trans inf_le_left
  have l : A ≤ b.site := i.trans inf_le_right
  exact ⟨A,h,res j k a.z,res l k b.z,smaller z j hg,smaller w l hh⟩

variable (p f k V)

abbrev Fields := ∀ x : V, Germ p f k x.val

/-- The sections form a submodule of all fields of germs,
over the actual ring of regular functions on the open. -/
def submodule : Submodule Γ(S.left,V) (Fields p f k V) where
  carrier := {z | (represented p f k).sheafify.pred z}
  zero_mem' := by
    intro x
    obtain ⟨T,h,i⟩ := below (p := p) (f := f) x.val V x.2
    exact ⟨T.openSet,h,homOfLE i,T.rep 0,fun y => ⟨y.2,Germ.zero_at T y.2⟩⟩
  add_mem' {z w} hz hw := by
    intro x
    obtain ⟨T,h,a,b,⟨i,ha⟩,⟨_,hb⟩⟩ := nearby ⟨z,hz⟩ ⟨w,hw⟩ x
    refine ⟨T.openSet,h,homOfLE i,T.rep (a+b),fun y => ⟨y.2,?_⟩⟩
    exact (congrArg₂ (·+·) (ha _ y.2) (hb _ y.2)).trans (Germ.add_at T y.2 a b)
  smul_mem' r z hz := by
    intro x
    let a : Section p f k V := ⟨z,hz⟩
    obtain ⟨T,h,c,_,⟨i,ha⟩,_⟩ := nearby a a x
    refine ⟨T.openSet,h,homOfLE i,T.rep (T.patch.regular i r • c),fun y => ⟨y.2,?_⟩⟩
    exact (congrArg (fun z : Germ p f k (⟨y.val,i y.2⟩ : V).val => r • z) (ha _ y.2)).trans
      (Germ.smul_at ⟨y.val,i y.2⟩ T y.2 i c r)

instance : AddCommGroup (Section p f k V) := inferInstanceAs (AddCommGroup (submodule p f k V))

instance : Module Γ(S.left,V) (Section p f k V) := inferInstanceAs (Module Γ(S.left,V) (submodule p f k V))

end LocalClass

end Sections

/-! ## Semilinearity of restriction -/

section Restriction

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace LocalClass

open Site TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V W : Opens S.left} (i : V ≤ W) (z : Section p f k W) (r : Γ(S.left,W))

theorem smul_restrict :
    restrict (r • z) i = (S.left.presheaf.map (homOfLE i).op r) • restrict z i := by
  apply Subtype.ext
  funext x
  let y : W := ⟨x.val,i x.2⟩
  let a : Germ p f k x.val := z.val y
  obtain ⟨T,h,t,w,_,hw,_⟩ := Germ.two V x.2 a a
  have he : T.patch.regular t (S.left.presheaf.map (homOfLE i).op r) = T.patch.regular (t.trans i) r :=
    ConcreteCategory.congr_hom (T.patch.regular_restrict t i) r
  have g := Germ.smul_at y T h (t.trans i) w r
  have b := Germ.smul_at x T h t w (S.left.presheaf.map (homOfLE i).op r)
  change r • T.atPoint y.val h w = T.atPoint x.val h (T.patch.regular (t.trans i) r • w) at g
  rw [he] at b
  have d : T.atPoint y.val h w = z.val y := hw
  rw [d] at g
  rw [hw] at b
  exact g.trans b.symm

variable (p f k)

/-- Restriction of sections is semilinear for restriction
of regular functions on the scheme. -/
def linearRestriction : Section p f k W →ₛₗ[(S.left.presheaf.map (homOfLE i).op).hom] Section p f k V where
  toFun z := restrict z i
  map_add' _ _ := rfl
  map_smul' r z := smul_restrict i z r

end LocalClass

end Restriction

/-! ## The sheaf of modules on the scheme -/

section Zariski

namespace LocalClass

open Opposite

variable {C : Type} [SmallCategory C] (R : Cᵒᵖ ⥤ RingCat.{0}) (F : Cᵒᵖ ⥤ Type 1)
  [∀ U, AddCommGroup (F.obj U)] [∀ U, Module (R.obj U) (F.obj U)]
  (h : ∀ U V (i : U ⟶ V) (x y : F.obj U), F.map i (x+y) = F.map i x + F.map i y)
  (g : ∀ U V (i : U ⟶ V) (r : R.obj U) (x : F.obj U), F.map i (r • x) = R.map i r • F.map i x)

def linearPresheaf : PresheafOfModules.{1} R where
  obj U := ModuleCat.of _ (F.obj U)
  map {U V} i := by
    let M := ModuleCat.of (R.obj U) (F.obj U)
    let N := (ModuleCat.restrictScalars (R.map i).hom).obj (ModuleCat.of (R.obj V) (F.obj V))
    let t : M →ₗ[R.obj U] N := {
      toFun := fun z => F.map i z
      map_add' := h U V i
      map_smul' := g U V i }
    exact ModuleCat.ofHom (X := M) (Y := N) t
  map_id U := by
    apply ConcreteCategory.hom_ext
    exact fun z => ConcreteCategory.congr_hom (F.map_id U) z
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    exact fun z => ConcreteCategory.congr_hom (F.map_comp i j) z

theorem forget_linear : (linearPresheaf R F h g).presheaf ⋙ forget AddCommGrpCat.{1} = F := rfl

theorem sheaf_linear (J : GrothendieckTopology C) (e : CategoryTheory.Presheaf.IsSheaf J F) :
    CategoryTheory.Presheaf.IsSheaf J (linearPresheaf R F h g).presheaf := by
  apply (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_comp J _ (forget AddCommGrpCat.{1})).mpr
  rw [forget_linear]
  exact e

end LocalClass

namespace LocalClass

open TopologicalSpace Opposite

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  (k : ℕ)

local instance addSections (U : (Opens S.left)ᵒᵖ) : AddCommGroup ((sheaf p f k).1.obj U) :=
  inferInstanceAs (AddCommGroup (Section p f k U.unop))

local instance scalarSections (U : (Opens S.left)ᵒᵖ) : Module (S.left.ringCatSheaf.obj.obj U) ((sheaf p f k).1.obj U) :=
  inferInstanceAs (Module Γ(S.left,U.unop) (Section p f k U.unop))

/-- The same sections and restrictions as a presheaf of
modules over the scheme's structure sheaf. -/
def presheafOfModules : PresheafOfModules.{1} S.left.ringCatSheaf.obj :=
  linearPresheaf S.left.ringCatSheaf.obj (sheaf p f k).1 (fun _ _ _ _ _ => rfl)
    (fun _ _ i r z => smul_restrict i.unop.le z r)

theorem forget_eq :
    (presheafOfModules p f k).presheaf ⋙ forget AddCommGrpCat.{1} = (sheaf p f k).1 :=
  forget_linear _ _ _ _

/-- The Zariski sheaf of relative algebraic cohomology
germs is a sheaf of modules over the structure sheaf. -/
def modules : SheafOfModules.{1} S.left.ringCatSheaf where
  val := presheafOfModules p f k
  isSheaf := sheaf_linear _ _ _ _ _ (sheaf p f k).2

theorem underlying : (modules p f k).val.presheaf ⋙ forget AddCommGrpCat.{1} = (sheaf p f k).1 :=
  forget_eq p f k

end LocalClass

end Zariski

/-! ## Semilinear evaluation on the categorical fiber -/

section Betti

namespace LocalClass

open TopologicalSpace

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V : Opens S.left} (z w : Section p f k V) (r : Γ(S.left,V)) (A : Site p f)
  (i : A.openSet ≤ V) (a b : A.Classes k)

theorem combined (h : Presents z (A.rep a)) (g : Presents w (A.rep b)) :
    Presents (r • z + w) (A.rep (A.patch.regular i r • a + b)) := by
  refine ⟨i,fun y hy => ?_⟩
  let x : V := ⟨y,i hy⟩
  have ha : z.val x = A.atPoint x.val hy a := h.choose_spec y hy
  have hb : w.val x = A.atPoint x.val hy b := g.choose_spec y hy
  have hs := Germ.smul_at x A hy i a r
  rw [← ha] at hs
  exact (congrArg₂ (·+·) hs hb).trans (Germ.add_at A hy _ b)

variable (s : Point S) (hs : origin s ∈ V)

theorem linear_value : values (r • z + w) s = Patch.evalRegular s hs r • values z s + values w s := by
  obtain ⟨T,h,c,d,hc,hd⟩ := nearby z w ⟨origin s,hs⟩
  obtain ⟨t,ht⟩ := (T.rep c).exists_lift s h
  let j : T.openSet ≤ V := hc.choose
  have he := combined z w r T j c d hc hd
  subst s
  rw [value _ he,value _ hc,value _ hd]
  exact (T.atlas.formula t c d _).trans (congrArg (fun e : ℂ => e • T.atlas.value c t + T.atlas.value d t)
    (T.patch.regular_eval j t hs r))

variable (p f k)

/-- Evaluation is semilinear for the regular functions
of the base and their values at the chosen complex point. -/
def evaluate : Section p f k V →ₛₗ[Patch.evalRegular s hs] Dual p f k s where
  toFun z := values z s
  map_add' z w := by simpa using linear_value z w 1 s hs
  map_smul' r z := by
    have h := linear_value (0 : Section p f k V) 0 1 s hs
    have hz : values (0 : Section p f k V) s = 0 := by simpa using h.symm
    simpa only [add_zero,hz] using linear_value z 0 r s hs

end LocalClass

end Betti

/-! ## Quantitative estimates for scalar periods -/

section Estimates

namespace LocalClass

open TopologicalSpace Opposite SharpLN SharpLN.LN SharpLN.Filtration

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left]
  {k : ℕ} {V : Opens S.left}

theorem module_sections : ↥((modules p f k).val.obj (op V)) = Section p f k V := rfl

/-- The sharp graph and polynomial zero-set estimates apply
to every algebraic section of the module sheaf. -/
theorem module_estimates {B L : Assignment} {G : ℕ → ℕ} (h : Common.Sharp L B G) (hl : Converse.Integrals L)
    (z : (modules p f k).val.obj (op V)) {b : ℕ} {D : Set (RealSpace b)} {u : C(D,Point S)}
    (hu : ∀ x, origin (u x) ∈ V) {α : Type} {l : RealSpace b → α} (hc : Semialgebraic u l) :
    ∃ N d, ∀ v, Along (z := z) (u := u) (l := l) v → Estimate B G D v (periodFormat N) d :=
  all_sections h hl S X Y p f k V z b D u α l hu hc

/-- In particular no cohomological agreement assumption
on a choice of representatives is needed. -/
theorem module_generator (J : ℕ → ℕ) (z : (modules p f k).val.obj (op V))
    {b : ℕ} {D : Set (RealSpace b)} {u : C(D,Point S)} (hu : ∀ x, origin (u x) ∈ V)
    {α : Type} {l : RealSpace b → α} (hc : Semialgebraic u l) {v : RealSpace b → ℂ}
    (hv : Along (z := z) (u := u) (l := l) v) :
    ∃ F d, LocalPeriods.Generated J (b+2) (graph D v) F d := by
  rw [← generated_eq]
  exact generates hu hc J hv

end LocalClass

end Estimates

/-! ## The intrinsic algebraic period theorem -/

section Combined

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace LocalClass

open TopologicalSpace Opposite

/-- The intrinsic period language, functoriality of its
algebraic classes, and the structure sheaf and its
specialization on actual scheme fibers. -/
def ModuleClaims : Prop := Claims ∧ (∀ J, Generated J = LocalPeriods.Generated J) ∧
  ∀ (S X Y : Space) [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X)
    [LocallyOfFiniteType p.left] [QuasiCompact p.left] [IsSeparated p.left] [IsClosedImmersion f.left] (k : ℕ),
    (modules p f k).val.presheaf ⋙ forget AddCommGrpCat = (sheaf p f k).1 ∧
    (∀ (A B C : Site p f) (h : B ≤ A) (g : C ≤ B) (z : A.Classes k), Site.res g k (Site.res h k z) = Site.res (g.trans h) k z) ∧
    (∀ (x : S.left) (a b : At p f k x), a.val.germ x a.2 = b.val.germ x b.2 ↔ CommonAt a b) ∧
    (∀ (V : Opens S.left) (z w : Section p f k V) (r : Γ(S.left,V)) (s : Point S) (hs : origin s ∈ V),
      values (r • z + w) s = Patch.evalRegular s hs r • values z s + values w s)

attribute [local irreducible] Claims Site.res Site.arrow Site.atPoint modules sheaf values

theorem module_verified : ModuleClaims := by
  refine ⟨verified,generated_eq,?_⟩
  intro S X Y _ p f _ _ _ _ k
  refine ⟨underlying p f k,?_,?_,?_⟩
  · intro A B C h g z
    exact Site.twice h g z
  · intro x a b
    exact equal_iff (a := a) (b := b)
  intro V z w r s hs
  exact linear_value z w r s hs

end LocalClass

end Combined
end SharpPeriods.LocalPeriods
