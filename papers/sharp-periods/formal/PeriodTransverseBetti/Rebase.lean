module

public import PeriodTransverseBetti.Horizontal
public import PeriodTransverseBetti.Unit

@[expose] public section

/-!
# The unique sheaf comparison determined by the cycles
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Inverse image of the prescribed flat sections
-/

section n0field

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical
open TopCat.Presheaf (stalkFunctor)
open RelativeBetti.Image (inc sheafify J)
variable {X Y : TopCat.{0}} (f : X ⟶ Y)
open HodgeSheaf
namespace Field
variable {V : Y → Type} [∀y,AddCommGroup (V y)] [∀y,Module ℂ (V y)] {A : Rule V}
  {W : X → Type} [∀x,AddCommGroup (W x)] [∀x,Module ℂ (W x)] {B : Rule W}
  (p : ∀x : X,V (f x) ≃ₗ[ℂ] W x)
  (s : ∀x v, v∈A.atPoint (f x) → (fun y => p y (v (f y)))∈B.atPoint x)

def apply (U : Opens Y) : A.sections U →ₗ[ℂ] B.sections ((Opens.map f).obj U) where
  toFun v := ⟨fun y => p y (v.val (f y)),fun x hx => s x _ (v.2.1 _ hx),
    fun x hx => (congrArg (p x) (v.2.2 _ hx)).trans (map_zero _)⟩
  map_add' _ _ := B.ext fun x _ => map_add (p x) _ _
  map_smul' _ _ := B.ext fun x _ => map_smul (p x) _ _

def map : A.sheaf ⟶ (over_ f).obj B.sheaf := ObjectProperty.homMk {
  app U := ModuleCat.ofHom (apply f p s U.unop)
  naturality U T i := by
    refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
    change apply f p s T.unop (A.res (leOfHom i.unop) v) =
      B.res (leOfHom ((Opens.map f).map i.unop)) (apply f p s U.unop v)
    apply Rule.ext
    intro x hx
    rw [B.res_eq _ _ hx]
    exact congrArg (p x) (A.res_eq (leOfHom i.unop) v (show f x∈T.unop from hx)) }

variable (a : A.System) (b : B.System)

theorem formula (x : X) (v : A.stalk (f x)) :
    b.fiber x (compareAt f (map f p s) x v) = p x (a.fiber (f x) v) := by
  obtain ⟨U,h,w,rfl⟩ := A.repr v
  have he := compare_germ f (map f p s) x U h w
  change compareAt f (map f p s) x (A.germ h w) =
    B.germ (show x∈(Opens.map f).obj U from h) (apply f p s U w) at he
  rw [he,a.at_germ,b.at_germ]
  rfl

include a b in
theorem iso : IsIso (induced f (map f p s)) := by
  apply induced_iso
  intro x
  let e := ((a.fiber (f x)).trans (p x)).trans (b.fiber x).symm
  have he (v) : compareAt f (map f p s) x v = e v :=
    (b.fiber x).eq_symm_apply.mpr (formula f p s a b x v)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ((funext he).symm ▸ e.bijective)

def comparison : (back f).obj A.sheaf ≅ B.sheaf := @asIso _ _ _ _ _ (iso f p s a b)

theorem evaluates (x : X) (v : A.stalk (f x)) :
    b.fiber x ((stalk x).map (comparison f p s a b).hom ((fiber f x A.sheaf).hom v)) =
      p x (a.fiber (f x) v) :=
  (congrArg (b.fiber x) (ConcreteCategory.congr_hom (compare_stalk f (map f p s) x) v)).trans
    (formula f p s a b x v)
end Field

end n0field

/-!
## Comparison with the actual relative Betti fibers
-/

section n0betti

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology Schemes AlgebraicGeometry
open AlgebraicGeometry GeometricPeriods HodgeSheaf
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  {f : X ⟶ Y} {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
abbrev onPoints (f : X ⟶ Y) : Points X ⟶ Points Y := RelativeBetti.Image.map f
abbrev betti (P : Pair Y) := P.space.rule P.degree
abbrev system (P : Pair Y) := RelativeBetti.Local.system P.space P.degree P.stable (RelativeBetti.contracts_scheme Y).joins
def cohom (P : Pair Y) : P.cohom ≅ (betti P).sheaf := RelativeBetti.Local.localSystem P.p P.i P.degree P.stable

def actual (P : Pair Y) (x : Points Y) : (stalk x).obj P.cohom ≅ ModuleCat.of ℂ (MixedComparison.V P x) :=
  (stalk x).mapIso (cohom P) ≪≫ ((system P).fiber x).toModuleIso

def bettiMap : (back (onPoints f)).obj (betti P).sheaf ≅ (betti Q).sheaf :=
  Field.comparison (onPoints f) (fun x => (MixedInverseImage.base C x).symm)
    (fun _ v hv => MixedInverseImage.pull_germ C v hv) (system P) (system Q)

def rebase : (back (onPoints f)).obj P.cohom ≅ Q.cohom :=
  (back (onPoints f)).mapIso (cohom P) ≪≫ bettiMap C ≪≫ (cohom Q).symm

def Reads (k : (back (onPoints f)).obj P.cohom ≅ Q.cohom) :=
  ∀ x : Points X,(fiber (onPoints f) x P.cohom).hom ≫ (stalk x).map k.hom ≫ (actual Q x).hom =
    (actual P (Schemes.along f x)).hom ≫ (MixedInverseImage.base C x).symm.toModuleIso.hom

private theorem commute {X Y : TopCat.{0}} (i : X ⟶ Y) (x : X) {A B : Sh Y} {L M : Sh X}
    (a : A ≅ B) (b : L ≅ M) (t : (back i).obj B ≅ M) {U W : Mod} (c : (stalk (i x)).obj B ⟶ U)
    (d : (stalk x).obj M ⟶ W) (q : U ⟶ W) (he : (fiber i x B).hom ≫ (stalk x).map t.hom ≫ d = c ≫ q) :
    (fiber i x A).hom ≫ (stalk x).map ((back i).map a.hom ≫ t.hom ≫ b.inv) ≫ (stalk x).map b.hom ≫ d =
      ((stalk (i x)).map a.hom ≫ c) ≫ q := by
  rw [Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,
    ←(stalk x).map_comp_assoc b.inv b.hom,Iso.inv_hom_id,(stalk x).map_id,Category.id_comp]
  rw [←Category.assoc,fiber_map,Category.assoc,he,Category.assoc]

theorem equals : Reads C (rebase C) := by
  intro x
  let i := onPoints f
  let p := fun x : Points X => (MixedInverseImage.base C x).symm
  have he : (fiber i x (betti P).sheaf).hom ≫ (stalk x).map (bettiMap C).hom ≫ ((system Q).fiber x).toModuleIso.hom =
      ((system P).fiber (i x)).toModuleIso.hom ≫ (p x).toModuleIso.hom := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun v => ?_
    exact Field.evaluates i p (fun _ w hw => MixedInverseImage.pull_germ C w hw) (system P) (system Q) x v
  exact commute i x (cohom P) (cohom Q) (bettiMap C) _ _ _ he

end n0betti

/-!
## The unique sheaf comparison determined by the cycles
-/

section n0unique

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology Schemes AlgebraicGeometry
open AlgebraicGeometry GeometricPeriods HodgeSheaf
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  {f : X ⟶ Y} {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
theorem ext {Z : TopCat.{0}} {F G : Sh Z} {u v : F ⟶ G}
    (h : ∀x : Z,(stalk x).map u = (stalk x).map v) : u=v := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun U => ?_)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun s => TopCat.Presheaf.section_ext G U.unop _ _ fun x hx => ?_
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ hx u.hom s).symm.trans
    ((ConcreteCategory.congr_hom (h x) _).trans (TopCat.Presheaf.stalkFunctor_map_germ_apply _ _ hx v.hom s))

theorem unique : ∃! k,Reads C k :=
  ⟨rebase C,equals C,fun _ h => Iso.ext (ext fun x =>
    (cancel_mono (actual Q x).hom).mp ((cancel_epi (fiber (onPoints f) x P.cohom).hom).mp
      ((h x).trans (equals C x).symm)))⟩

end n0unique

end
end SharpPeriods.TransverseBetti
