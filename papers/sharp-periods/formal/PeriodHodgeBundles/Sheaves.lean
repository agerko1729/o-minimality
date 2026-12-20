module

public import PeriodAlgebraicBundle.Connection
public import PeriodHodgeComparison.Pairing
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

/-! # Section, stalk and dual maps for morphisms of algebraic modules -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Map

open AlgebraicGeometry CategoryTheory AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M N : X.left.Modules} (f : M ⟶ N) (x : X.left)

def app (O : X.left.Opens) : Γ(M,O) →ₗ[Γ(X.left,O)] Γ(N,O) := (f.val.app (.op O)).hom

def map : M.presheaf ⟶ N.presheaf := ((SheafOfModules.toSheaf X.left.ringCatSheaf).map f).hom

theorem cut {U V : X.left.Opens} (h : V ≤ U) (s : Γ(M,U)) :
    Stalk.cut N h (app f U s) = app f V (Stalk.cut M h s) :=
  (ConcreteCategory.congr_hom ((map f).naturality (homOfLE h).op) s).symm

def stalkMap : Stalk.space M x →+ Stalk.space N x := ((TopCat.Presheaf.stalkFunctor Ab x).map (map f)).hom

theorem germ {U : X.left.Opens} (hx : x ∈ U) (s : Γ(M,U)) :
    stalkMap f x (Stalk.germ M x hx s) = Stalk.germ N x hx (app f U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx (map f) s

set_option backward.isDefEq.respectTransparency false in
def stalk : Stalk.space M x →ₗ[Stalk.ring x] Stalk.space N x where
  __ := stalkMap f x
  map_smul' a b := by
    obtain ⟨U,hu,a,rfl⟩ := X.left.presheaf.exists_germ_eq a
    obtain ⟨V,hv,b,rfl⟩ := M.presheaf.exists_germ_eq b
    have h : x ∈ U ⊓ V := ⟨hu,hv⟩
    change stalkMap f x (Stalk.scalar x hu a • Stalk.germ M x hv b) =
      Stalk.scalar x hu a • stalkMap f x (Stalk.germ M x hv b)
    rw [← Stalk.scalar_cut x inf_le_left h,← Stalk.germ_cut M x inf_le_right h,
      ← Stalk.germ_smul,germ,germ,map_smul,Stalk.germ_smul]

variable (p : Schemes.Point X)

def dual : Dual N p →ₗ[ℂ] Dual M p where
  toFun a := a.comp (stalk f (Schemes.origin p))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem eval {U : X.left.Opens} (w : Γ(M,U)) (a : Dual N p) : (dual f p a).eval w = a.eval (app f U w) := by
  by_cases h : Schemes.origin p ∈ U
  · rw [Dual.eq_germ _ _ h,Dual.eq_germ _ _ h]
    exact congrArg a (germ f _ h w)
  simp [Dual.eval,h]

end SharpPeriods.HodgeBundles.Map


end

/-! ## The fiber image of an algebraic submodule -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Map

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {M N : X.left.Modules} (f : N ⟶ M) (p : Schemes.Point X)

/-- Extension of the map of sheaves to the complex fibers. -/
def fiber : Fibre N p →ₗ[ℂ] Fibre M p := (dual f p).dualMap

theorem section_fiber {U : X.left.Opens} (s : Γ(N,U)) :
    fiber f p (sectionValue s p) = sectionValue (app f U s) p := by
  ext a
  exact eval f p s a

/-- An algebraic subbundle is split on every stalk. -/
def Split : Prop := ∀ x : X.left, ∃ g : Stalk.space M x →ₗ[Stalk.ring x] Stalk.space N x,
  LeftInverse g (stalk f x)

theorem Split.onto (h : Split f) : Surjective (dual f p) := by
  obtain ⟨g,hg⟩ := h (Schemes.origin p)
  intro w
  refine ⟨w.comp g,?_⟩
  ext x
  exact congrArg w (hg x)

theorem Split.injective (h : Split f) : Injective (fiber f p) := by
  intro a b he
  ext t
  obtain ⟨w,rfl⟩ := h.onto f p t
  exact LinearMap.congr_fun he w

variable {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} {F : Connection M} (B : Comparison A F)

def betti := (B.toDR p).symm.toLinearMap.comp (fiber f p)
def space := (betti f p B).range

theorem section_betti {U : X.left.Opens} (s : Γ(N,U)) :
    betti f p B (sectionValue s p) = B.sectionClass (app f U s) p :=
  congrArg (B.toDR p).symm (section_fiber f p s)

theorem section_mem {U : X.left.Opens} (s : Γ(N,U)) : B.sectionClass (app f U s) p ∈ space f p B :=
  ⟨sectionValue s p,section_betti f p B s⟩

namespace Frame
variable {U : Op X} (e : AlgebraicBundle.Frame.Basis N U.val) (h : p ∈ Op.locus U)

def dualBasis : Dual N p ≃ₗ[ℂ] (Fin e.r → ℂ) where
  __ := Dual.equiv U h e
  map_add' a b := by
    funext i
    change (a+b).eval (e.frame le_rfl i) = a.eval (e.frame le_rfl i) + b.eval (e.frame le_rfl i)
    simp only [Dual.eq_germ _ _ h,LinearMap.add_apply]
  map_smul' a b := by
    funext i
    change (a • b).eval (e.frame le_rfl i) = a • b.eval (e.frame le_rfl i)
    simp only [Dual.eq_germ _ _ h,LinearMap.smul_apply]

def basis : Module.Basis (Fin e.r) ℂ (Fibre N p) :=
  (Pi.basisFun ℂ (Fin e.r)).map ((dotProductEquiv ℂ (Fin e.r)).trans (dualBasis p e h).dualMap)

theorem basis_eq (i : Fin e.r) : basis p e h i = sectionValue (e.frame le_rfl i) p := by
  ext a
  rw [basis,Module.Basis.map_apply,Pi.basisFun_apply]
  change (Pi.single i 1 : Fin e.r → ℂ) ⬝ᵥ dualBasis p e h a = _
  simp only [single_dotProduct,one_mul]
  rfl

include h in
theorem spans : space f p B = Submodule.span ℂ (range (fun i => B.sectionClass (app f _ (e.frame le_rfl i)) p)) := by
  let b := basis p e h
  have he : (fun i => B.sectionClass (app f _ (e.frame le_rfl i)) p) = betti f p B ∘ b := by
    funext i
    rw [comp_apply,show b i = _ from basis_eq p e h i,section_betti]
  rw [he,range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top]
  rfl

include h in
theorem rank (hs : Split f) : Module.finrank ℂ (space f p B) = e.r := by
  have hi : Injective (betti f p B) := (B.toDR p).symm.injective.comp (hs.injective f p)
  rw [space,← (LinearEquiv.ofInjective (betti f p B) hi).finrank_eq,Module.finrank_eq_card_basis (basis p e h),Fintype.card_fin]

end Frame

end SharpPeriods.HodgeBundles.Map


end

/-! ## Exactness on algebraic stalks -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Sheaves

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicBundle
open scoped AlgebraicGeometry

variable (X : Schemes.Space)

abbrev forget := SheafOfModules.toSheaf.{0} X.left.ringCatSheaf

abbrev sheafify := PresheafOfModules.sheafification.{0} (𝟙 X.left.ringCatSheaf.obj)

set_option backward.isDefEq.respectTransparency false in
private theorem colimits : PreservesFiniteColimits (forget X) := by
  have _ : PreservesFiniteColimits (sheafify X ⋙ forget X) :=
    comp_preservesFiniteColimits (PresheafOfModules.toPresheaf X.left.ringCatSheaf.obj)
      (presheafToSheaf _ AddCommGrpCat)
  refine ⟨fun J _ _ => ⟨fun {F} => ?_⟩⟩
  let K := F ⋙ SheafOfModules.forget X.left.ringCatSheaf
  let e : F ≅ K ⋙ sheafify X := Functor.isoWhiskerLeft F
    (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.left.ringCatSheaf.obj)).counit).symm
  have _ : PreservesColimit (K ⋙ sheafify X) (forget X) :=
    preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves (sheafify X) (colimit.isColimit K))
      (isColimitOfPreserves (sheafify X ⋙ forget X) (colimit.isColimit K))
  exact preservesColimit_of_iso_diagram (forget X) e.symm

abbrev atPoint (x : X.left) : X.left.Modules ⥤ Ab := forget X ⋙ TopCat.Sheaf.forget Ab X.left.toTopCat ⋙ TopCat.Presheaf.stalkFunctor Ab x

instance zeroes (x : X.left) : (atPoint X x).PreservesZeroMorphisms := by
  constructor
  intro M N
  ext a
  change Map.stalkMap (0 : M ⟶ N) x a = 0
  obtain ⟨U,h,b,rfl⟩ := (Scheme.Modules.presheaf (X := X.left) M).exists_germ_eq a
  exact (Map.germ (0 : M ⟶ N) x h b).trans (map_zero _)

private theorem limit_stalk (Y : TopCat.{0}) (x : Y) :
    PreservesFiniteLimits (TopCat.Sheaf.forget Ab Y ⋙ TopCat.Presheaf.stalkFunctor Ab x) := inferInstance

private theorem colimit_stalk (Y : TopCat.{0}) (x : Y) :
    PreservesFiniteColimits (TopCat.Sheaf.forget Ab Y ⋙ TopCat.Presheaf.stalkFunctor Ab x) := inferInstance

private theorem limit_eval (Y : TopCat.{0}) (O : TopologicalSpace.Opens Y) :
    PreservesFiniteLimits (TopCat.Sheaf.forget Ab Y ⋙ (evaluation _ Ab).obj (.op O)) := by
  exact comp_preservesFiniteLimits (sheafToPresheaf _ Ab) _

variable {X} (S : ShortComplex X.left.Modules)

theorem stalk_exact (h : S.ShortExact) (x : X.left) :
    Injective (Map.stalk S.f x) ∧ Surjective (Map.stalk S.g x) ∧
      ∀ w, Map.stalk S.g x w = 0 → ∃ v, Map.stalk S.f x v = w := by
  have _ : PreservesFiniteColimits (forget X) := colimits X
  let G := TopCat.Sheaf.forget Ab X.left.toTopCat ⋙ TopCat.Presheaf.stalkFunctor Ab x
  have _ : PreservesFiniteLimits (atPoint X x) :=
    @comp_preservesFiniteLimits _ _ _ _ _ _ (forget X) G _ (limit_stalk X.left.toTopCat x)
  have _ : PreservesFiniteColimits (atPoint X x) :=
    @comp_preservesFiniteColimits _ _ _ _ _ _ (forget X) G _ (colimit_stalk X.left.toTopCat x)
  let A := S.map (atPoint X x)
  have ha : A.ShortExact := h.map_of_exact (atPoint X x)
  exact ⟨(AddCommGrpCat.mono_iff_injective A.f).mp ha.mono_f,
    (AddCommGrpCat.epi_iff_surjective A.g).mp ha.epi_g,(ShortComplex.ab_exact_iff A).mp ha.exact⟩

end SharpPeriods.HodgeBundles.Sheaves


end

/-! ## Algebraic subbundles from exact sequences of sheaves -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Sheaves

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicBundle
open scoped AlgebraicGeometry Schemes

private theorem retract {R Y Z W : Type} [CommRing R] [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [Module R Y] [Module R Z] [Module R W] {d : ℕ} (b : Module.Basis (Fin d) R W)
    (f : Y →ₗ[R] Z) (g : Z →ₗ[R] W) (hi : Injective f) (hs : Surjective g)
    (hn : ∀ y, g (f y) = 0) (he : ∀ z, g z = 0 → ∃ y, f y = z) :
    ∃ a : Z →ₗ[R] Y, LeftInverse a f := by
  choose u hu using fun i => hs (b i)
  let t := b.constr R u
  have ht : g.comp t = LinearMap.id := by
    apply b.ext
    intro i
    simpa [t] using hu i
  let r : Z →ₗ[R] Z := LinearMap.id - t.comp g
  have hr (z) : r z ∈ f.range := he _ (by
    change g (z - t (g z)) = 0
    rw [map_sub,show g (t (g z)) = g z from LinearMap.congr_fun ht _,sub_self])
  let e := LinearEquiv.ofInjective f hi
  refine ⟨e.symm.toLinearMap.comp (r.codRestrict f.range hr),fun y => e.injective ?_⟩
  rw [LinearMap.comp_apply,LinearEquiv.coe_coe,e.apply_symm_apply]
  apply Subtype.ext
  change f y - t (g (f y)) = f y
  rw [hn,map_zero,sub_zero]

variable {X : Schemes.Space} (S : ShortComplex X.left.Modules)

theorem split (h : S.ShortExact) [SheafOfModules.IsLocallyFree S.X₃] [SheafOfModules.IsFiniteType S.X₃] :
    Map.Split S.f := by
  intro x
  obtain ⟨O,hO,⟨D⟩⟩ := Frame.local_basis S.X₃ x
  obtain ⟨hi,hs,he⟩ := stalk_exact S h x
  let P := S.map (atPoint X x)
  exact retract (Stalk.basis D x hO) _ _ hi hs (fun y => ConcreteCategory.congr_hom P.zero y) he

variable {N M : X.left.Modules} (f : N ⟶ M) [Mono f]

theorem sections_injective (O : X.left.Opens) : Injective (Map.app f O) := by
  let B : X.left.Modules ⥤ Ab := forget X ⋙ TopCat.Sheaf.forget Ab X.left.toTopCat ⋙ (evaluation _ Ab).obj (.op O)
  have _ : PreservesFiniteLimits B := @comp_preservesFiniteLimits _ _ _ _ _ _ (forget X)
    (TopCat.Sheaf.forget Ab X.left.toTopCat ⋙ (evaluation _ Ab).obj (.op O)) _ (limit_eval X.left.toTopCat O)
  have h : Mono (B.map f) := B.map_mono f
  exact (AddCommGrpCat.mono_iff_injective _).mp h

theorem locally_free_quotient [SheafOfModules.IsLocallyFree (cokernel f)] [SheafOfModules.IsFiniteType (cokernel f)] :
    Map.Split f := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have h : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel S (cokernelIsCokernel f))
    inferInstance inferInstance
  exact @split _ S h (inferInstanceAs (SheafOfModules.IsLocallyFree (cokernel f)))
    (inferInstanceAs (SheafOfModules.IsFiniteType (cokernel f)))

end SharpPeriods.HodgeBundles.Sheaves
