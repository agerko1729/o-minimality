module

public import PeriodHodgeBundles.Weights
public import PeriodAlgebraicBundle.Disc
public import PeriodHodgeBundles.Projection

@[expose] public section

/-! # Flat Betti coordinates and values of algebraic sections -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Flat

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F) (D : Local F)

def evaluate (x : Schemes.Point X) : Vec D.r →ₗ[ℂ] V x :=
  if h : x ∈ D.O then (B.coframe (D.basis x h)).toLinearMap else 0

def frame := LinearMap.pi (evaluate B D)

def pull (x : Schemes.Point X) (U : Submodule ℂ (V x)) := U.comap (evaluate B D x)

variable {x : Schemes.Point X} (hx : x ∈ D.O)

include hx in
theorem flat [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] (v : Vec D.r) :
    frame B D v ∈ A x := by
  have he : frame B D v = B.mapBack (constantSection D (dotProductEquiv ℂ (Fin D.r) v)) := by
    funext y
    change evaluate B D y v = _
    by_cases h : y ∈ D.O
    · simp only [evaluate,Comparison.mapBack,constantSection,dite_eq_left h]
      rfl
    simp only [evaluate,Comparison.mapBack,constantSection,dite_eq_right h,LinearMap.zero_apply,map_zero]
  rw [he]
  exact B.mapBack_mem (constant_mem D hx _)

include hx in
theorem equiv : evaluate B D x = (B.coframe (D.basis x hx)).toLinearMap := dite_eq_left hx

include hx in
theorem onto : Surjective (evaluate B D x) := by rw [equiv B D hx]; exact (B.coframe _).surjective

def read {O : X.left.Opens} (a : Γ(M,O)) (y : Schemes.Point X) : Vec D.r :=
  fun i => (D.family (Pi.single i 1) y).eval a

include hx in
theorem reading {O : X.left.Opens} (a : Γ(M,O)) : evaluate B D x (read D a x) = B.sectionClass a x := by
  rw [equiv B D hx]
  apply (B.toDR x).injective
  apply (D.basis x hx).dualMap.injective
  apply (Pi.basisFun ℂ (Fin D.r)).ext
  intro i
  rw [Pi.basisFun_apply]
  change B.toDR x (B.coframe (D.basis x hx) (read D a x)) (D.basis x hx (Pi.single i 1)) =
    B.toDR x (B.sectionClass a x) (D.basis x hx (Pi.single i 1))
  rw [B.coframe_eval,dotProduct_single,mul_one,Comparison.sectionClass,LinearEquiv.apply_symm_apply,D.eqn]
  rfl

def axis : ℂ →L[ℂ] Vec 1 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ

variable {p : ℂ → Schemes.Point X} {z : ℂ} (hp : Curve p z) (hD : p z ∈ D.O)
    (C : Chart M) (hC : p z ∈ Op.locus C.U)

include hp hD hC in
theorem variation : ∃ δ : Derivation ℂ C.ring C.ring, ∀ a : C.sections,
    AnalyticAt ℂ (fun w => read D a (p w)) z ∧
    HasDerivAt (fun w => read D a (p w)) (read D ((F.affine C.U).apply δ a) (p z)) z := by
  let q : Vec 1 → Schemes.Point X := fun y => p (y 0)
  obtain ⟨δ,hδ⟩ := C.tangent_exists hp hC (axis 1)
  refine ⟨δ,fun a => ?_⟩
  have ha (i) : AnalyticAt ℂ (fun w => read D a (q w) i) (axis z) :=
    (D.flat (Pi.single i 1)).analytic _ _ hp hD _ hC a
  refine ⟨AnalyticAt.pi (fun i => (ha i).comp (axis.analyticAt _)),hasDerivAt_pi.mpr fun i => ?_⟩
  have hd := (D.flat (Pi.single i 1)).rule _ _ hp hD C.U hC _ δ hδ a
  have he := (ha i).differentiableAt.hasFDerivAt.comp_hasDerivAt z axis.hasFDerivAt.hasDerivAt
  exact he.congr_deriv hd

end SharpPeriods.HodgeBundles.Flat


end

/-! ## Algebraic generators in a horizontal frame -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Flat

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M N P : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F) (D : Local F)

def columns (n r : ℕ) : (Fin n → Vec r) →L[ℂ] Hom n r :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp ((Pi.basisFun ℂ (Fin n)).constr ℂ).toLinearMap).toContinuousLinearMap

theorem column {n r : ℕ} (a : Fin n → Vec r) (i : Fin n) :
    columns n r a (Pi.basisFun ℂ (Fin n) i) = a i :=
  (Pi.basisFun ℂ (Fin n)).constr_basis ℂ a i

theorem within {n r : ℕ} (a : Fin n → Vec r) (W : Submodule ℂ (Vec r)) (h : ∀ i, a i ∈ W) (v : Vec n) :
    columns n r a v ∈ W := by
  have he : ⊤ ≤ W.comap (columns n r a).toLinearMap := by
    rw [← (Pi.basisFun ℂ (Fin n)).span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change columns n r a _ ∈ W
    rw [column]; exact h i
  exact he (Submodule.mem_top (x := v))

variable (f : N ⟶ M) {U : Op X} (e : AlgebraicBundle.Frame.Basis N U.val)

def presented (x : Schemes.Point X) := columns e.r D.r (fun i => read D (Map.app f _ (e.frame le_rfl i)) x)

variable {x : Schemes.Point X} (hx : x ∈ D.O) (hu : x ∈ Op.locus U)

include hx hu in
theorem identifies :
    (evaluate B D x).comp (presented D f e x).toLinearMap =
      (Map.betti f x B).comp (Map.Frame.basis x e hu).equivFun.symm.toLinearMap := by
  let b := Map.Frame.basis x e hu
  apply (Pi.basisFun ℂ (Fin e.r)).ext
  intro i
  have he : b.equivFun.symm (Pi.basisFun ℂ (Fin e.r) i) = b i := by
    apply b.equivFun.injective
    rw [b.equivFun.apply_symm_apply,Pi.basisFun_apply]
    funext j
    simp only [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
  change evaluate B D x (presented D f e x _) = Map.betti f x B (b.equivFun.symm _)
  rw [he,show b i = _ from Map.Frame.basis_eq x e hu i,Map.section_betti,presented,column,reading B D hx]

include B hx hu in
theorem independent (hs : Map.Split f) : Injective (presented D f e x) := by
  have hi : Injective (Map.betti f x B) := (B.toDR x).symm.injective.comp (hs.injective f x)
  intro v w h
  have he := identifies B D f e hx hu
  exact (Map.Frame.basis x e hu).equivFun.symm.injective (hi ((LinearMap.congr_fun he v).symm.trans
    ((congrArg (evaluate B D x) h).trans (LinearMap.congr_fun he w))))

include hx hu in
theorem image : (presented D f e x).toLinearMap.range = pull B D x (Map.space f x B) := by
  have he := identifies B D f e hx hu
  have hi : Injective (evaluate B D x) := by rw [equiv B D hx]; exact (B.coframe _).injective
  ext w
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(LinearMap.congr_fun he v).symm⟩
  rintro ⟨v,hv⟩
  obtain ⟨t,rfl⟩ := (Map.Frame.basis x e hu).equivFun.symm.surjective v
  exact ⟨t,hi ((LinearMap.congr_fun he t).trans hv)⟩

end SharpPeriods.HodgeBundles.Flat


end

/-! ## Constant weight subspaces in a flat coframe -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Flat

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M N P : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F) (D : Local F) (f : N ⟶ M)

def sub (x : Schemes.Point X) := pull B D x (Map.space f x B)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem joint (M N : X.left.Modules)
    [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N] (x : Schemes.Point X) :
    ∃ C : Chart M, x ∈ Op.locus C.U ∧ Nonempty (AlgebraicBundle.Frame.Basis N C.U.val) := by
  obtain ⟨O,ho,⟨E⟩⟩ := AlgebraicBundle.Frame.local_basis N (Schemes.origin x)
  obtain ⟨C,hc,h⟩ := shrink M O _ ho
  exact ⟨C,hc,⟨E.restrict h⟩⟩

theorem rank (h : Map.Split f) {x : Schemes.Point X} (hx : x ∈ D.O) :
    ∀ᶠ y in 𝓝 x, Module.finrank ℂ (sub B D f y) = Module.finrank ℂ (sub B D f x) := by
  obtain ⟨C,hc,⟨E⟩⟩ := joint M N x
  have eqn (y) (hy : y ∈ D.O) (hk : y ∈ Op.locus C.U) : Module.finrank ℂ (sub B D f y) = E.r := by
    rw [sub,← image B D f E hy hk,LinearMap.finrank_range_of_inj (independent B D f E hy hk h)]
    exact Module.finrank_fin_fun _
  filter_upwards [D.opened.eventually_mem hx,(Op.open_locus C.U).eventually_mem hc] with y hy hk
  rw [eqn _ hy hk,eqn _ hx hc]

theorem fixed (h : Map.Split f) (hp : Hodge.Parallel A (fun x v => v ∈ Map.space f x B))
    {x : Schemes.Point X} (hx : x ∈ D.O) : ∀ᶠ y in 𝓝 x, sub B D f y = sub B D f x := by
  let W := sub B D f x
  let E := Module.finBasis ℂ W
  have hm (i) : ∀ᶠ y in 𝓝 x, (E i).val ∈ sub B D f y := by
    filter_upwards [hp x _ (flat B D hx (E i).val)] with y hy
    exact hy.mpr (E i).property
  filter_upwards [rank B D f h hx,eventually_all.mpr hm] with y hr hy
  symm
  apply Submodule.eq_of_le_of_finrank_eq _ hr.symm
  have he : ⊤ ≤ (sub B D f y).comap W.subtype := by
    rw [← E.span_eq,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact hy i
  exact fun _ hz => he (Submodule.mem_top (x := ⟨_,hz⟩))

end SharpPeriods.HodgeBundles.Flat


end

/-! ## Griffiths transversality in a flat coframe -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Flat

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open Hodge (Vec)
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M N P : X.left.Modules} {F : Connection M}
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F) (D : Local F) (f : N ⟶ M) (g : P ⟶ M)
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {p : ℂ → Schemes.Point X} {z : ℂ} (hp : Curve p z) (hD : p z ∈ D.O)

include hp hD in
theorem projector (hi : Map.Split f) (hsub : Map.space f (p z) B ≤ Map.space g (p z) B)
    (ht : Map.Lowers f g F) : Projection (fun w => sub B D f (p w)) (sub B D g (p z)) z := by
  obtain ⟨C,hC,⟨E⟩⟩ := joint M N (p z)
  let σ := fun i => Map.app f C.U.val (E.frame le_rfl i)
  let G := presented D f E ∘ p
  obtain ⟨δ,hδ⟩ := variation D hp hD C hC
  let V := fun w i => read D (σ i) (p w)
  let T := fun i => read D ((F.affine C.U).apply δ (σ i)) (p z)
  have ha : AnalyticAt ℂ V z := AnalyticAt.pi fun i => (hδ (σ i)).1
  have hd : HasDerivAt V T z := hasDerivAt_pi.mpr fun i => (hδ (σ i)).2
  let L := columns E.r D.r
  have han : AnalyticAt ℂ G z := (L.analyticAt _).comp ha
  refine projection han (independent B D f E hD hC hi) ?_ (fun _ hw => hsub hw) ?_
  · filter_upwards [(curve_continuous hp).eventually (D.opened.eventually_mem hD),
      (curve_continuous hp).eventually ((Op.open_locus C.U).eventually_mem hC)] with w hw hk
    exact image B D f E hw hk
  have he : deriv G z = L T := (L.hasFDerivAt.comp_hasDerivAt z hd).deriv
  rw [he]
  refine within T _ fun i => ?_
  change evaluate B D _ (read D _ _) ∈ Map.space g _ B
  rw [reading B D hD]
  obtain ⟨a,he⟩ := ht C.U δ (E.frame le_rfl i)
  change Map.app g _ a = (F.affine C.U).apply δ (σ i) at he
  rw [← he]
  exact Map.section_mem g _ B _

end SharpPeriods.HodgeBundles.Flat
