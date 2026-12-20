module

public import PeriodAlgebraicBundleSheaf.Germs

@[expose] public section

/-! # Evaluation of local regular functions agrees in both sheaf models -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F) {V W : S.left.Opens}
variable (x : Schemes.Point S) (U : Op S)
omit [Smooth S.hom] in
theorem test (h : x ∈ Op.locus U) (a : Op.ring U) :
    Patch.evalRegular x (show Schemes.origin x∈U.val from h) a = Op.value U a x := by
  let B := Patch.test x
  let hU : IsAffineOpen U.val := U.property
  have he : B.regular (Patch.atTest x h) = CommRingCat.ofHom (Op.char U h).toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    exact (Site.regular U B _).trans (congrArg Over.Hom.left (Op.point_char U h)).symm
  rw [Op.value_eq _ _ h]
  exact ConcreteCategory.congr_hom he a

variable (hx : Schemes.origin x ∈ V)
include D in
theorem value (a : Γ(S.left,V)) :
    Stalk.char x (Stalk.scalar _ hx a) = Patch.evalRegular x hx a := by
  obtain ⟨C,h,i⟩ := shrink D.M V _ hx
  let B := Patch.test x
  rw [← Stalk.scalar_cut _ i h a,Stalk.char_germ x C.U h,← test x C.U h]
  exact ConcreteCategory.congr_hom (B.regular_restrict (Patch.atTest x h) i) a

include hx in
theorem period_add (a b : Γ(D.M,V)) (u : P.cycles x) :
    D.period (a+b) x u = D.period a x u + D.period b x u := by
  simp only [← D.eval,AlgebraicBundle.Dual.eq_germ _ _ hx,map_add]
theorem period_smul (r : Γ(S.left,V)) (a : Γ(D.M,V)) (u : P.cycles x) :
    D.period (r • a) x u = Patch.evalRegular x hx r * D.period a x u := by
  simp only [← D.eval,AlgebraicBundle.Dual.eq_germ _ _ hx,Stalk.germ_smul,map_smulₛₗ,
    smul_eq_mul,value D x hx]

end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## The canonical morphism of algebraic module sheaves -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F) {V W : S.left.Opens}
open AlgebraicBundleClasses (realizes)
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
attribute [local instance] AlgebraicBundleIntrinsic.compact

def linear (V : S.left.Opens) : Section P.p P.i P.degree V →ₗ[Γ(S.left,V)] Γ(D.M,V) where
  toFun := (realizes D hr).apply
  map_add' z w := by
    refine AlgebraicBundleClasses.unique D _ ((realizes D hr).evaluates _) ?_
    intro x hx b
    rw [period_add D x hx,(realizes D hr).evaluates z x hx,(realizes D hr).evaluates w x hx]
    exact (DFunLike.congr_fun (map_add (LocalClass.evaluate P.p P.i P.degree x hx) z w) b).symm
  map_smul' r z := by
    refine AlgebraicBundleClasses.unique D _ ((realizes D hr).evaluates _) ?_
    intro x hx b
    rw [RingHom.id_apply,period_smul D x hx,(realizes D hr).evaluates z x hx]
    exact (DFunLike.congr_fun (map_smulₛₗ (LocalClass.evaluate P.p P.i P.degree x hx) r z) b).symm

abbrev intrinsic (P : GeometricPeriods.Pair S) [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] :=
  source P.p P.i P.degree
abbrev gauss (P : GeometricPeriods.Pair S) [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] :=
  connection P.p P.i P.degree
abbrev compare (V : S.left.Opens) := (linear D hr V).comp (read P.p P.i P.degree V).toLinearMap
theorem restrict (i : W≤V) (a : Γ(intrinsic P,V)) :
    compare D hr W (Stalk.cut (intrinsic P) i a) = Stalk.cut D.M i (compare D hr V a) := by
  change (realizes D hr).apply (read P.p P.i P.degree W (Stalk.cut (intrinsic P) i a)) = _
  rw [cut,(realizes D hr).restrict]
  rfl

def morphism : intrinsic P ⟶ D.M where
  val.app U := ModuleCat.ofHom (compare D hr U.unop)
  val.naturality {U V} i := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact restrict D hr i.unop.le z

def Matches (e : intrinsic P ⟶ D.M) := ∀(V : S.left.Opens) (w : Γ(intrinsic P,V)),
  AlgebraicBundleClasses.Matches D (read P.p P.i P.degree V w) (e.app V w)

theorem periods : Matches D (morphism D hr) := fun _ _ => (realizes D hr).evaluates _
theorem unique {e g : intrinsic P ⟶ D.M} (h : Matches D e) (l : Matches D g) : e=g := by
  ext V a
  exact AlgebraicBundleClasses.unique _ _ (h _ a) (l _ a)

end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## Agreement at each germ with the covariant derivative on an algebraic chart -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F) {V W : S.left.Opens}
open AlgebraicBundleClasses (realizes)
attribute [local instance] AlgebraicBundleIntrinsic.compact
open AlgebraicBundleIntrinsic (local_)
variable (U : Op S) (C : Chart D.M) [Nontrivial C.ring]
  (A : Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (h : C.U≤U)
abbrev site : LocalClass.Site P.p P.i := ⟨AlgebraicBundleClasses.test D C,A⟩
include h in
theorem inside : (site D C A).openSet≤U.val := fun _ hx => h ((AlgebraicBundleClasses.range_eq D C).subset hx)
theorem field : Site.algebra (inside D U C A h) = Op.res U C.U h := by
  let B := AlgebraicBundleClasses.test D C
  let i := inside D U C A h
  let u : IsAffineOpen U.val := U.property
  let v : IsAffineOpen C.U.val := C.U.property
  have e : B.regular i = Op.rho U C.U h := by
    apply Spec.map_injective
    apply (cancel_mono u.fromSpec).mp
    exact (Site.regular U B _).trans (u.map_fromSpec v _).symm
  exact AlgHom.ext fun a => ConcreteCategory.congr_hom e a

variable (d : Site.Derv U)
theorem prolonged : Site.slope (inside D U C A h) d=Op.prolong U C.U h d := by
  apply Site.unique
  rw [field]
  exact Op.related U C.U h d

variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
attribute [local irreducible] Schemes.Regions.covering Embeddings.generators FormalConnection.gauss
set_option maxHeartbeats 700000 in
theorem localizes (z : Local P.p P.i P.degree U) (w : A.Classes P.degree)
    (hz : Presents z (local_ D C A w)) :
    Stalk.cut D.M (show C.U.val≤U.val from h) ((realizes D hr).apply (act d z)) =
      Stalk.cut D.M (show C.U.val≤U.val from h) ((D.F.affine U).apply d ((realizes D hr).apply z)) := by
  let e := Op.prolong U C.U h d
  have he : Presents (act d z) (local_ D C A ((AlgebraicBundleCovariant.gauss D C A).apply e w)) := by
    have g := represents (T:=site D C A) d z w (inside D U C A h) hz
    change Presents (act d z) (local_ D C A ((AlgebraicBundleCovariant.gauss D C A).apply (Site.slope (inside D U C A h) d) w)) at g
    rw [prolonged] at g
    exact g
  rw [D.F.res h (Op.related U C.U h d),AlgebraicBundleCovariant.localizes D C A hr _ _ he,
    AlgebraicBundleCovariant.germ D C A hr z w hz]

end SharpPeriods.AlgebraicBundleSheaf


end

/-! ## The global comparison is a morphism of left D-modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleSheaf
open CategoryTheory AlgebraicGeometry LocalPeriods LocalPeriods.LocalClass AlgebraicBundle
open scoped Topology Schemes AlgebraicGeometry AffineArithmetic
variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (hr : RegularSingular D.F) {V W : S.left.Opens}
open AlgebraicBundleClasses (realizes)
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
attribute [local instance] AlgebraicBundleIntrinsic.compact

open AlgebraicBundleAction (Linear)
theorem horizontal : AlgebraicBundleAction.Flat D.F (gauss P) (morphism D hr) := by
  intro U d a
  change (D.F.affine U).apply d ((realizes D hr).apply (read P.p P.i P.degree U.val a)) =
    (realizes D hr).apply (read P.p P.i P.degree U.val (delta P.p P.i P.degree d a))
  rw [evaluates]
  let z := read P.p P.i P.degree U.val a
  apply RationalMorphism.separates
  intro x hx t
  obtain ⟨C,hu,i,hc,A,w,hz,_⟩ := AlgebraicBundleCovariant.near D hr z ⟨_,hx⟩
  have := hu
  have e := localizes D hr U C A i d z w hz
  exact (t.restrict i hc _).symm.trans ((congrArg t.eval e.symm).trans (t.restrict i hc _))

abbrev dModule := AlgebraicBundleAction.lift (gauss P)
def Identifies (m : intrinsic P ⟶ D.M) :=
  Matches D m ∧ Linear (AlgebraicBundleAction.lift D.F) (dModule (P:=P)) m

theorem linearity : Identifies D (morphism D hr) :=
  ⟨periods D hr,(AlgebraicBundleAction.morphism _ _ _).mpr (horizontal D hr)⟩
include hr in
theorem comparison : ∃!m,Identifies D m :=
  ⟨morphism D hr,linearity D hr,fun _ h => unique D h.1 (periods D hr)⟩
variable [Smooth P.p.left] [Smooth (P.i ≫ P.p).left]

def equiv (V : S.left.Opens) : Γ(intrinsic P,V) ≃ₗ[Γ(S.left,V)] Γ(D.M,V) :=
  (read P.p P.i P.degree V).trans (LinearEquiv.ofBijective (linear D hr V) (AlgebraicBundleIntrinsic.bijective D hr))
def inverse : D.M ⟶ intrinsic P where
  val.app U := ModuleCat.ofHom (equiv D hr U.unop).symm.toLinearMap
  val.naturality {U V} i := by
    refine ConcreteCategory.hom_ext _ _ fun z => ?_
    let h := i.unop.le
    change (equiv D hr _).symm (Stalk.cut D.M h z)=Stalk.cut (intrinsic P) h ((equiv D hr _).symm z)
    apply (equiv D hr _).injective
    rw [LinearEquiv.apply_symm_apply]
    change _ = compare D hr _ _
    rw [restrict]
    exact congrArg (Stalk.cut D.M h) ((equiv D hr _).apply_symm_apply z).symm
def iso : intrinsic P ≅ D.M where
  hom := morphism D hr
  inv := inverse D hr
  hom_inv_id := by ext V z; exact (equiv D hr V).symm_apply_apply z
  inv_hom_id := by ext V z; exact (equiv D hr V).apply_symm_apply z

include hr in
theorem isomorphism :
    ∃!e : intrinsic P ≅ D.M,Matches D e.hom ∧
      AlgebraicBundleAction.Isomorphism (AlgebraicBundleAction.lift D.F) (dModule (P:=P)) e := by
  refine ⟨iso D hr,⟨periods D hr, (linearity D hr).2,?_⟩,fun e he => Iso.ext (unique D he.1 (periods D hr))⟩
  intro U g a
  let k := equiv D hr U.val
  let F := (dModule (P:=P)).affine U
  let B := (AlgebraicBundleAction.lift D.F).affine U
  change F.act g (k.symm a) = k.symm (B.act g a)
  apply k.injective
  have he : B.act g (k (k.symm a)) = k (F.act g (k.symm a)) := (linearity D hr).2 U g (k.symm a)
  rw [← he,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end SharpPeriods.AlgebraicBundleSheaf
