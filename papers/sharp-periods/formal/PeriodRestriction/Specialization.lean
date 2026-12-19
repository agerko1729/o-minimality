module

public import PeriodLocalPeriods.Value

@[expose] public section

/-!
# Regular functions and the scalar action on the integration functional
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## The action of regular functions on affine tests -/

section Regular

namespace Patch

variable {S : Space} (U : Patch S) {V W : TopologicalSpace.Opens S.left}
  (h : range U.enter.left ⊆ (V : Set S.left))

include h in
theorem above : ⊤ ≤ U.enter.left ⁻¹ᵁ V := fun x _ => h (mem_range_self x)

def regular : Γ(S.left,V) ⟶ U.ring :=
  U.enter.left.appLE V ⊤ (U.above h) ≫ (Scheme.ΓSpecIso U.ring).hom

theorem regular_restrict (i : V ≤ W) :
    S.left.presheaf.map (homOfLE i).op ≫ U.regular h = U.regular (h.trans i) := by
  unfold regular
  rw [← Category.assoc]
  exact congrArg (· ≫ (Scheme.ΓSpecIso U.ring).hom) (Scheme.Hom.map_appLE U.enter.left (U.above h) (homOfLE i).op)

theorem regular_pull {P : Patch S} (g : Map P U) (j : range P.enter.left ⊆ (V : Set S.left)) :
    U.regular h ≫ CommRingCat.ofHom g.hom.toRingHom = P.regular j := by
  have he : Spec.map (CommRingCat.ofHom g.hom.toRingHom) ≫ U.enter.left = P.enter.left :=
    congrArg Over.Hom.left g.overBase
  unfold regular
  rw [Category.assoc,← Scheme.ΓSpecIso_naturality,← Category.assoc]
  let b := Spec.map (CommRingCat.ofHom g.hom.toRingHom)
  have ha := Scheme.Hom.appLE_comp_appLE b U.enter.left V ⊤ ⊤ (U.above h) (show ⊤ ≤ b ⁻¹ᵁ ⊤ from le_rfl)
  have hb : b ≫ U.enter.left = P.enter.left := he
  have htop : b.appLE ⊤ ⊤ le_rfl = b.appTop := (Scheme.Hom.app_eq_appLE b (U := ⊤)).symm
  rw [htop] at ha
  simp only [hb] at ha
  exact congrArg (· ≫ (Scheme.ΓSpecIso P.ring).hom) ha

end Patch

namespace Patch

variable {S : Space} {V : TopologicalSpace.Opens S.left} (s : Point S) (h : origin s ∈ V)

abbrev test : Patch S := ⟨CommRingCat.of ℂ,s⟩

include h in
theorem atTest : range (test s).enter.left ⊆ (V : Set S.left) := by
  rintro _ ⟨x,rfl⟩
  let _ : Subsingleton (affine ℂ).left := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have he : (test s).enter.left x = origin s := congrArg s.left (Subsingleton.elim _ _)
  rw [he]
  exact h

/-- Evaluation of a regular function at a complex point. -/
def evalRegular : Γ(S.left,V) →+* ℂ := ((test s).regular (atTest s h)).hom

variable (U : Patch S) (i : range U.enter.left ⊆ (V : Set S.left)) (t : U.parameter)

theorem regular_eval (hx : origin (U.base t) ∈ V) (r : Γ(S.left,V)) :
    algebraMapOf t (U.regular i r) = evalRegular (U.base t) hx r := by
  let g : (test (U.base t)).Map U := ⟨algebraMapOf t,congrArg (· ≫ U.enter) (spec_recover t)⟩
  exact ConcreteCategory.congr_hom (U.regular_pull i g (atTest _ hx)) r

end Patch

end Regular

/-! ## Regular scalars on the scheme and its affine intersection diagram -/

section Linearity

attribute [local irreducible] Schemes.Regions.covering Embeddings.generators

namespace Atlas

open AffineRings AlgebraicPairs Cech Cycles.Transport

variable {m k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] [Nontrivial K] {A : Covering m K}
  [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  {E : Layout A.cochains} {Z : Type} [TopologicalSpace Z]
  {B : Bundle E.base.Ambient Z} {U : Set E.base.Ambient} {F : Family B U m}
  (P : A.Atlas E F) (s : Character K) (hs : E.base.store s ∈ U)
  (a b : A.cochains.Cohomology k) (r : K)

def rawValue : (singular k).obj (B.fiber (E.base.store s)) →ₗ[ℂ] ℂ := (P.pairing a).value (E.base.store s)

include hs in
theorem affine_formula : rawValue P s (r • a + b) = s r • rawValue P s a + rawValue P s b := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (P.realize.equiv k hs).surjective v
  let T := E.geometry A.constant A.cancel k
  let M := E.realize A.constant
  have he (c : A.cochains.Cohomology k) :
      rawValue P s c (P.realize.equiv k hs w) = Hartshorne.readClass T M Subset.rfl c (E.base.store s) w :=
    AlgebraicPairs.agrees _ _ _ _ _ c hs w
  rw [LinearMap.add_apply,LinearMap.smul_apply,he,he,he]
  exact congrFun (Hartshorne.read_linear (mem_univ _) T M Subset.rfl s.toRingHom (E.over_point A.constant s) a b r) w

end Atlas

namespace Atlas

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {U : Patch S}
  (A : Atlas p f U) {k : ℕ} (s : U.parameter) (a b : A.Classes k) (r : U.ring)

theorem formula : A.value (r • a + b) s = algebraMapOf s r • A.value a s + A.value b s := by
  let E := A.regions.ambient (U.projection p) A.layout
  have he := affine_formula E (algebraMapOf s) (mem_univ _) a b r
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (compare p f U s k).surjective x
  rw [LinearMap.add_apply,LinearMap.smul_apply,value_eq,value_eq,value_eq,Regions.period_eq,Regions.period_eq,Regions.period_eq]
  exact DFunLike.congr_fun he (bettiEquiv (U.projection p) s (U.mark p f) A.coordinates k v)

end Atlas

end Linearity
end SharpPeriods.LocalPeriods
