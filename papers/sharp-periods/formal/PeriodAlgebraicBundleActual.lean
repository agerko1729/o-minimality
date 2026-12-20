module

public import PeriodAlgebraicBundleTower
public import PeriodHodgeBundles.Sheaves
public import PeriodGeometricPeriods.Recover
public import PeriodGeometricDirect.Equation

@[expose] public section

/-! # Transferring an algebraic frame across an isomorphism of module sheaves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActual
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes Topology
variable {X : Schemes.Space} {M N : X.left.Modules}

variable (e:N≅M)
abbrev chartIso (U:X.left.Opens) : N.over U ≅ M.over U := (SheafOfModules.overFunctor _ U).mapIso e
def generators (q:SheafOfModules.LocalGeneratorsData.{0} M) : SheafOfModules.LocalGeneratorsData.{0} N where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  generators i := (q.generators i).ofEpi ((chartIso e (q.X i)).inv)
include e in
theorem free [SheafOfModules.IsLocallyFree M] : SheafOfModules.IsLocallyFree N := by
  obtain ⟨q,h⟩ := SheafOfModules.IsLocallyFree.exists_isLocallyFreeData (M:=M)
  have eq (i:q.I) : IsIso ((q.generators i).ofEpi ((chartIso e (q.X i)).inv)).π := by
    have ha := h.isIso i
    have hb : IsIso ((q.generators i).π ≫ (chartIso e (q.X i)).inv) := inferInstance
    exact Eq.mpr (congrArg (fun t=>IsIso t) ((q.generators i).ofEpi_π (chartIso e (q.X i)).inv)) hb
  exact ⟨generators e q,⟨eq⟩⟩
include e in
theorem finite [SheafOfModules.IsFiniteType M] : SheafOfModules.IsFiniteType N := by
  obtain ⟨q,h⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  refine ⟨generators e q,⟨fun i=>?_⟩⟩
  have hi := h.isFiniteType i
  exact inferInstanceAs ((q.generators i).ofEpi ((chartIso e (q.X i)).inv)).IsFiniteType

open HodgeBundles.Map
theorem comp {U:X.left.Opens} (v:Γ(N,U)) : app e.inv U (app e.hom U v)=v :=
  congrArg (fun f:N⟶N => f.app U v) e.hom_inv_id
def sectionIso (U:X.left.Opens) : Γ(N,U) ≃ₗ[Γ(X.left,U)] Γ(M,U) where
  __ := app e.hom U
  invFun := app e.inv U
  left_inv := comp e
  right_inv := comp e.symm
def basis {U:X.left.Opens} (E:Frame.Basis N U) : Frame.Basis M U where
  r := E.r
  frame h := (E.frame h).map (sectionIso e _)
  res h k i := by
    simp only [Module.Basis.map_apply]
    exact (cut e.hom k (E.frame h i)).trans (congrArg (app e.hom _) (E.res h k i))
def chart (C:Chart N) : Chart M where
  U := C.U
  basis := basis e C.basis
  n := C.n
  t := C.t
  d := C.d
  coordinates := C.coordinates
  Q := C.Q

end SharpPeriods.AlgebraicBundleActual


end

/-! ## Sections of the transported analytic solution sheaf -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActual
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes Topology
variable {X : Schemes.Space} {M N : X.left.Modules}

open HodgeBundles.Map (dual fiber eval app section_fiber)
variable (F:Connection M) (G:Connection N) (f:N⟶M) (e:N≅M) (x:Schemes.Point X)
theorem dual_left (w:Dual N x) : dual e.hom x (dual e.inv x w)=w := by
  apply LinearMap.ext;intro v
  obtain ⟨U,hu,s,rfl⟩ := N.presheaf.exists_germ_eq v
  change (dual e.hom x (dual e.inv x w)) (Stalk.germ N _ hu s) = w (Stalk.germ N _ hu s)
  rw [←Dual.eq_germ,←Dual.eq_germ,HodgeBundles.Map.eval,HodgeBundles.Map.eval,comp]
def dualIso : Dual M x ≃ₗ[ℂ] Dual N x where
  __ := dual e.hom x
  invFun := dual e.inv x
  left_inv := dual_left e.symm x
  right_inv := dual_left e x
def fiberIso : Fibre N x ≃ₗ[ℂ] Fibre M x := (dualIso e x).dualMap

theorem solution (h:AlgebraicBundleAction.Flat F G f) {O} {w:DualSection M} (p:Horizontal F O w) :
    Horizontal G O (fun y=>dual f y (w y)) := by
  constructor
  · intro n q z a b U c v
    simp only [HodgeBundles.Map.eval]
    exact p.analytic q z a b U c _
  intro n q z a b U c u d hd v
  simp only [HodgeBundles.Map.eval]
  have k : app f U.val ((G.affine U).apply d v) = (F.affine U).apply d (app f U.val v) := (h U d v).symm
  rw [k]
  exact p.rule q z a b U c u d hd _

theorem field (h:AlgebraicBundleAction.Flat F G f) {s:Field N} (hs:s∈kernel G x) :
    (fun y=>fiber f y (s y))∈kernel F x :=
  fun O ho _ hg=>hs O ho _ (solution F G f h hg)

variable (a:AlgebraicBundleAction.Flat F G e.hom) (b:AlgebraicBundleAction.Flat G F e.inv)
variable {V:Schemes.Point X → Type} [∀x,AddCommGroup (V x)] [∀x,Module ℂ (V x)] {B:Hodge.Germs V}
  (C:Comparison B F)
def transport : Comparison B G where
  toDR y := (C.toDR y).trans (fiberIso e y).symm
  flat y s := by
    rw [C.flat y s]
    constructor
    · exact fun h=>field G F e.inv y b h
    intro h
    have t := field F G e.hom y a h
    change (fun z=>fiberIso e z ((fiberIso e z).symm (C.toDR z (s z))))∈kernel F y at t
    simpa only [LinearEquiv.apply_symm_apply] using t

theorem class_eq {U:X.left.Opens} (v:Γ(N,U)) :
    (transport F G e a b C).sectionClass v x=C.sectionClass (e.hom.app U v) x :=
  congrArg (C.toDR x).symm (section_fiber e.hom x v)

end SharpPeriods.AlgebraicBundleActual


end

/-! ## The algebraic connection matrix in corresponding frames -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActual
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes Topology
variable {X : Schemes.Space} {M N : X.left.Modules}

variable (F:Connection M) (G:Connection N) (e:N≅M) (h:AlgebraicBundleAction.Flat F G e.hom)
include h in
theorem matrix (C:Chart N) : (chart e C).matrix F=C.matrix G := by
  funext i a b
  change Fin C.n at i
  change Fin C.r at a b
  let v : C.sections ≃ₗ[C.ring] Op.sections C.U M := sectionIso e C.U.val
  change (C.frame.map v).repr ((F.affine C.U).apply (C.d i) ((C.frame.map v) a)) b=
    C.frame.repr ((G.affine C.U).apply (C.d i) (C.frame a)) b
  have eq : (F.affine C.U).apply (C.d i) (v (C.frame a)) = v ((G.affine C.U).apply (C.d i) (C.frame a)) := h _ _ _
  rw [Module.Basis.map_apply,eq,Module.Basis.map_repr,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]
include h in
theorem rational (hr:Rational F) : Rational G := by
  apply (rational_iff G).mpr
  intro C
  have hh := (rational_iff F).mp hr (chart e C)
  rw [matrix F G e h C] at hh
  exact hh
include h in
theorem regular (hr:RegularSingular F) : RegularSingular G := by
  apply (singular_iff G).mpr
  intro C
  have hh := (singular_iff F).mp hr (chart e C)
  rw [matrix F G e h C] at hh
  exact hh

end SharpPeriods.AlgebraicBundleActual


end

/-! ## The shifted analytic de Rham comparison on the intrinsic relative sheaf -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActual
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleSupportedPull (Computed)
open AlgebraicBundleSheaf (intrinsic gauss IsoClaim Matches)
open GeometricPeriods (Pair Image)
variable {X:Schemes.Space} [Smooth X.hom] (P:Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (h:Computed P)
attribute [local instance] AlgebraicBundleIntrinsic.compact

abbrev standard := GeometricGlobal.image P 0
def chosen : intrinsic P ≅ (standard P).M := (h.1 0).choose
theorem identifies : Matches (standard P) (chosen P h).hom := (h.1 0).choose_spec.1.1
theorem flat : AlgebraicBundleAction.Flat (standard P).F (gauss P) (chosen P h).hom ∧
    AlgebraicBundleAction.Flat (gauss P) (standard P).F (chosen P h).inv :=
  (AlgebraicBundleAction.iso _ _ _).mp (h.1 0).choose_spec.1.2
include h in
theorem locallyFree : SheafOfModules.IsLocallyFree (intrinsic P) := free (chosen P h)
include h in
theorem finiteType : SheafOfModules.IsFiniteType (intrinsic P) := finite (chosen P h)

def comparison : Comparison P.germs (gauss P) :=
  transport _ _ (chosen P h) (flat P h).1 (flat P h).2 (standard P).identify

variable (d:ℤ)
def image : Image P :=
  letI := locallyFree P h
  letI := finiteType P h
  Image.ofComparison P (gauss P) (comparison P h) d
theorem module_eq : (image P h d).M = intrinsic P := rfl
theorem gauss_eq : (image P h d).F = gauss P := rfl
theorem shift : (image P h d).shift=d := rfl
theorem period {V:X.left.Opens} (s:Γ(intrinsic P,V)) (x:Schemes.Point X) (b:P.cycles x) :
    (image P h d).period s x b=(standard P).period ((chosen P h).hom.app V s) x b := by
  have := locallyFree P h
  have := finiteType P h
  unfold image
  rw [Image.period_ofComparison]
  have e := class_eq (standard P).F (gauss P) (chosen P h) x (flat P h).1 (flat P h).2 (standard P).identify s
  exact LinearMap.congr_fun e b
theorem identity : Matches (image P h d) (𝟙 (intrinsic P)) := by
  intro V s x hx b
  exact (period P h d s x b).trans (identifies P h _ s x hx b)
theorem quasi : Rational (image P h d).F := by
  have := locallyFree P h
  have := finiteType P h
  exact rational _ _ (chosen P h) (flat P h).1 (GeometricGlobal.rational P 0)
theorem logarithmic : RegularSingular (image P h d).F := (quasi P h d).singular
theorem global : WeylKatz.Bundle.Global (image P h d).F :=
  GeometricComparison.global _ GeometricDirect.gaussManin (logarithmic P h d)

end SharpPeriods.AlgebraicBundleActual


end

/-! ## An intrinsic realization criterion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActual
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleSupportedPull (Computed)
open AlgebraicBundleSheaf (intrinsic gauss IsoClaim Matches)
open GeometricPeriods (Pair Image)
variable {X:Schemes.Space} [Smooth X.hom] (P:Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (h:Computed P)
attribute [local instance] AlgebraicBundleIntrinsic.compact

section
variable [SheafOfModules.IsLocallyFree (intrinsic P)] [SheafOfModules.IsFiniteType (intrinsic P)]
    {d:ℤ} (e:AnalyticDR.Realizes (gauss P) P.cohom d)
def direct : Image P := ⟨intrinsic P,gauss P,d,e⟩
theorem converse (a:RegularSingular (gauss P)) (b:Matches (direct P e) (𝟙 (intrinsic P))) :
    Computed P := by
  have hall (D:Image P) (hr:RegularSingular D.F) : IsoClaim D := by
    have r := IntegralTraits.rational _ (GeometricComparison.global D GeometricDirect.gaussManin hr)
    obtain ⟨v,hv,_⟩ := AlgebraicBundleRestriction.geometric D (direct P e) r a
    have k : Matches D v.hom := fun U s x hx z => (hv.1.1 U s x hx z).trans (b U s x hx z)
    exact ⟨v,⟨k,hv.2⟩,fun t ht=>Iso.ext (AlgebraicBundleSheaf.unique D ht.1 k)⟩
  exact ⟨fun d=>hall _ (GeometricGlobal.regular P d),hall⟩
end

def Actual (d:ℤ) := ∃ (_ : SheafOfModules.IsLocallyFree (intrinsic P))
    (_ : SheafOfModules.IsFiniteType (intrinsic P)) (v:AnalyticDR.Realizes (gauss P) P.cohom d),
    WeylKatz.Bundle.Global (gauss P) ∧ Rational (gauss P) ∧ RegularSingular (gauss P) ∧
      Matches (direct P v) (𝟙 (intrinsic P))
include h in
theorem actual (d:ℤ) : Actual P d :=
  ⟨locallyFree P h,finiteType P h,(image P h d).comparison,global P h d,quasi P h d,logarithmic P h d,identity P h d⟩
theorem criterion (d:ℤ) : Actual P d ↔ Computed P := by
  refine ⟨?_,fun h=>actual P h d⟩
  rintro ⟨_,_,e,_,_,a,b⟩
  exact converse P e a b

end SharpPeriods.AlgebraicBundleActual


end

/-! ## Intrinsic periods and the derived category -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActual
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeComparison
open scoped AlgebraicGeometry Schemes Topology
open AlgebraicBundleSupportedPull (Computed)
open AlgebraicBundleSheaf (intrinsic gauss IsoClaim Matches)
open GeometricPeriods (Pair Image)
variable {X:Schemes.Space} [Smooth X.hom] (P:Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (h:Computed P)
attribute [local instance] AlgebraicBundleIntrinsic.compact

open AlgebraicBundleSupportedAtlas (Around)
open AlgebraicBundleSupportedPull (computes)
theorem supported (hg:Around P.p P.i) (d:ℤ) : Actual P d := actual P (computes P hg) d

structure Claims : Prop where
  entire : ∀{X:Schemes.Space} [Smooth X.hom] (P:Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left], Around P.p P.i → ∀d:ℤ, Actual P d
  criterion : ∀{X:Schemes.Space} [Smooth X.hom] (P:Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] (d:ℤ), Actual P d ↔ Computed P
  regular : ∀{X:Schemes.Space} [Smooth X.hom] (P:Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] [SheafOfModules.IsLocallyFree (intrinsic P)]
    [SheafOfModules.IsFiniteType (intrinsic P)] {d:ℤ} (v:AnalyticDR.Realizes (gauss P) P.cohom d),
    RegularSingular (gauss P) → Matches (direct P v) (𝟙 (intrinsic P)) → Computed P
theorem verified : Claims where
  entire := @supported
  criterion := @criterion
  regular := @converse

end SharpPeriods.AlgebraicBundleActual
