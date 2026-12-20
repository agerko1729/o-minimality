module

public import PeriodHodgeBundles.Sheaves
public import PeriodHodgeSystem.Charts
public import PeriodHodgeComparison.Frame

@[expose] public section

/-! # The induced connection on an invariant algebraic submodule -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Map

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicBundle
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} {N P M : X.left.Modules} (f : N ⟶ M) (g : P ⟶ M) (F : Connection M)

/-- The derivative of each section in the first image belongs to the second. -/
def Lowers : Prop := ∀ (U : Op X) (δ : Derivation ℂ (Op.ring U) (Op.ring U)) (s : Op.sections U N),
  (F.affine U).apply δ (app f U.val s) ∈ (app g U.val).range

abbrev Invariant := Lowers f f F

variable {f F} (h : Invariant f F) (U : Op X) (δ : Derivation ℂ (Op.ring U) (Op.ring U))

def lift (s : Op.sections U N) : Op.sections U N := (h U δ s).choose

theorem lifted (s : Op.sections U N) : app f U.val (lift h U δ s) = (F.affine U).apply δ (app f U.val s) :=
  (h U δ s).choose_spec

variable [Mono f]

def op : Op.sections U N →+ Op.sections U N where
  toFun := lift h U δ
  map_zero' := Sheaves.sections_injective f U.val (by simp only [lifted,map_zero])
  map_add' a b := Sheaves.sections_injective f U.val (by simp only [lifted,map_add])

def operator : Derivation ℂ (Op.ring U) (Op.ring U) →ₗ[Op.ring U] Op.sections U N →+ Op.sections U N where
  toFun δ := op h U δ
  map_add' a b := by
    ext w
    apply Sheaves.sections_injective f U.val
    change app f U.val (lift h U (a+b) w) = app f U.val (lift h U a w + lift h U b w)
    simp only [lifted,map_add,AddMonoidHom.add_apply]
  map_smul' a b := by
    ext w
    apply Sheaves.sections_injective f U.val
    change app f U.val (lift h U (a • b) w) = app f U.val (a • lift h U b w)
    simp only [lifted,map_smul,AddMonoidHom.smul_apply]

def flat : FormalConnection.Flat (Op.ring U) (Op.sections U N) where
  apply := operator h U
  leibniz δ a s := by
    apply Sheaves.sections_injective f U.val
    change app f U.val (lift h U δ (a • s)) = app f U.val (δ a • s + a • lift h U δ s)
    simp only [lifted,map_add,map_smul,(F.affine U).leibniz]
  bracket δ ε η e s := by
    apply Sheaves.sections_injective f U.val
    change app f U.val (lift h U η s) =
      app f U.val (lift h U δ (lift h U ε s) - lift h U ε (lift h U δ s))
    simp only [lifted,map_sub,(F.affine U).bracket _ _ _ e]

def restricted : Connection N where
  affine U := flat h U
  res {U V} k {D E} hg w := by
    apply Sheaves.sections_injective f V.val
    let hh : V.val ≤ U.val := k
    change app f _ (Stalk.cut N hh (lift h U D w)) = app f _ (lift h V E (Stalk.cut N hh w))
    rw [lifted,← cut f,← cut f,lifted]
    exact F.res k hg _

theorem horizontal {O : Set (Schemes.Point X)} {a : DualSection M} (ha : Horizontal F O a) :
    Horizontal (restricted h) O (fun p => dual f p (a p)) := by
  constructor
  · intro _ p x hp hx V hv w
    simp only [eval]
    exact ha.analytic p x hp hx V hv _
  intro _ p x hp hx V hv v d hd w
  simp only [eval]
  change _ = (a (p x)).eval (app f V.val (lift h V d w))
  rw [lifted]
  exact ha.rule p x hp hx V hv v d hd _

end SharpPeriods.HodgeBundles.Map


end

/-! ## Algebraic invariant submodules have parallel Betti images -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles.Map

open AlgebraicGeometry CategoryTheory AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {N M : X.left.Modules} {f : N ⟶ M} [Mono f]
    {F : Connection M} (h : Invariant f F)

theorem in_kernel {p : Schemes.Point X} {a : HodgeComparison.Field N} (ha : a ∈ kernel (restricted h) p) :
    (fun y => fiber f y (a y)) ∈ kernel F p :=
  fun O ho _ hg => ha O ho _ (horizontal h hg)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
    {V : Schemes.Point X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {A : Hodge.Germs V} (B : Comparison A F)

include h in
theorem parallel : Hodge.Parallel A (fun x v => v ∈ space f x B) := by
  intro x a ha
  obtain ⟨D,hd,_⟩ := solutions F x univ_mem
  obtain ⟨E,he,_⟩ := solutions (restricted h) x univ_mem
  let L y (hy : y ∈ D.O) := (B.toDR y).trans (D.basis y hy).dualMap
  let T y (hy : y ∈ D.O) (hey : y ∈ E.O) := (L y hy).toLinearMap.comp
    ((betti f y B).comp (E.basis y hey).dualMap.symm.toLinearMap)
  have iff' y hy hey (v : V y) : v ∈ space f y B ↔ L y hy v ∈ (T y hy hey).range := by
    constructor
    · rintro ⟨w,rfl⟩
      refine ⟨(E.basis y hey).dualMap w,?_⟩
      change L _ _ (betti _ _ _ ((E.basis _ hey).dualMap.symm _)) = _
      rw [LinearEquiv.symm_apply_apply]
    rintro ⟨w,hw⟩
    exact ⟨_,(L y hy).injective hw⟩
  have con (b : ∀ y, V y) (hb : b ∈ A x) : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ D.O, L y hy (b y) = L x hd (b x) := by
    filter_upwards [const_of_kernel D hd ((B.flat x b).mp hb)] with y e hy
    change (D.basis y hy).dualMap (B.toDR y (b y)) = _
    rw [e,constantSection,dite_eq_left hy]
    apply LinearMap.ext
    intro v
    exact congrArg (L x hd (b x)) ((D.basis y hy).symm_apply_apply v)
  let e := (Pi.basisFun ℂ (Fin E.r)).dualBasis
  have hh (i) : ∀ᶠ y in 𝓝 x, ∀ hy hey, T y hy hey (e i) = T x hd he (e i) := by
    let s := fun y => fiber f y (constantSection E (e i) y)
    have hs : s ∈ kernel F x := in_kernel h (constant_mem E he _)
    filter_upwards [con _ (B.mapBack_mem hs)] with y h' hy hey
    specialize h' hy
    simp only [Comparison.mapBack,s,constantSection,dite_eq_left he,dite_eq_left hey] at h'
    exact h'
  filter_upwards [D.opened.eventually_mem hd,E.opened.eventually_mem he,con a ha,eventually_all.mpr hh]
    with y hy hey hs hv
  have ht : T y hy hey = T x hd he := e.ext fun i => hv i hy hey
  rw [iff' y hy hey,iff' x hd he,ht,hs]

end SharpPeriods.HodgeBundles.Map
