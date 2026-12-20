module

public import PeriodAlgebraicBundleSmooth

@[expose] public section

/-! # Equality of intrinsic germs from equality of their fiber periods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntrinsic
open CategoryTheory AlgebraicGeometry
open AlgebraicBundle AlgebraicBundleClasses AlgebraicBundleSheet
open LocalPeriods LocalPeriods.LocalClass
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    (D : GeometricPeriods.Image P) {V : X.left.Opens}
omit [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] in
theorem compact : QuasiCompact P.p.left := by
  have : IsLocallyNoetherian P.X.left := LocallyOfFiniteType.isLocallyNoetherian P.X.hom
  have : AlgebraicGeometry.IsNoetherian P.X.left := ⟨⟩
  infer_instance
variable (C : AlgebraicBundle.Chart D.M) [Nontrivial C.ring]
    (A : Atlas P.p P.i (AlgebraicBundleClasses.test D C))
abbrev local_ (u : A.Classes P.degree) : Representative P.p P.i P.degree :=
  ⟨AlgebraicBundleClasses.test D C,A,u⟩
theorem presents (z : Section P.p P.i P.degree V) (a : Representative P.p P.i P.degree)
    (ha : Presents z a) (h : C.U.val ≤ a.openSet) : ∃u,Presents z (local_ D C A u) := by
  obtain ⟨hv,he⟩ := ha
  let U := AlgebraicBundleClasses.test D C
  have hU : range U.enter.left ⊆ a.domain := (range_eq D C).subset.trans h
  let g := U.submap a.patch hU
  let F := AffineRings.affine U.ring
  let b := a.restrict g F
  let u := b.chart.change A _ b.z
  refine ⟨u,fun _ hx => hv (hU hx),fun x hx => ?_⟩
  exact (he x (hU hx)).trans ((Representative.step (.patch a g F) (hU hx) hx).trans
    (Representative.step (.chart b A) hx hx))
variable [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] (hD : RegularSingular D.F)
include D hD in
theorem equal {z w : Section P.p P.i P.degree V}
    (h : ∀x,Schemes.origin x∈V → values z x=values w x) : z=w := by
  apply Subtype.ext
  funext y
  obtain ⟨a,ha,hu⟩ := neighborhood z y
  obtain ⟨b,hb,hv⟩ := neighborhood w y
  obtain ⟨T,hT,hW⟩ := shrink D.M (a.openSet ⊓ b.openSet) y.val ⟨ha,hb⟩
  have : Nontrivial T.ring := nonempty D T hT
  have := compact (P := P)
  obtain ⟨B⟩ := exists_atlas P.p P.i (AlgebraicBundleClasses.test D T)
  obtain ⟨u,he⟩ := presents D T B z a hu (hW.trans inf_le_left)
  obtain ⟨v,hf⟩ := presents D T B w b hv (hW.trans inf_le_right)
  have eq : u=v := by
    apply AlgebraicBundleSmooth.faithful D T B hD
    intro x
    let t := Schemes.specMap x
    exact (LocalClass.value z he t).symm.trans ((h _ (he.choose (mem_range_self (Schemes.origin t)))).trans
      (LocalClass.value w hf t))
  subst v
  have hx : y.val ∈ (local_ D T B u).domain := (range_eq D T).superset hT
  exact (he.choose_spec _ hx).trans (hf.choose_spec _ hx).symm
theorem injective : Injective ((realizes D hD).apply (V:=V)) := by
  intro z w h
  apply equal D hD
  intro x hx
  apply LinearMap.ext
  intro b
  rw [← (realizes D hD).evaluates z x hx b,← (realizes D hD).evaluates w x hx b,h]
end SharpPeriods.AlgebraicBundleIntrinsic


end

/-! ## Surjectivity on every Zariski open of the stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntrinsic
open CategoryTheory AlgebraicGeometry
open AlgebraicBundle AlgebraicBundleClasses AlgebraicBundleSheet
open LocalPeriods LocalPeriods.LocalClass
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    (D : GeometricPeriods.Image P) {V : X.left.Opens}
variable [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] (hD : RegularSingular D.F)
variable (t : Γ(D.M,V))
def Given {W : X.left.Opens} (z : Section P.p P.i P.degree W) :=
  ∀ x,Schemes.origin x∈W → ∀ b : P.cycles x,values z x b=D.period t x b
include hD in
theorem near (y : V) : ∃W:X.left.Opens,y.val∈W ∧ W≤V ∧ ∃z : Section P.p P.i P.degree W,Given D t z := by
  obtain ⟨T,hT,hV⟩ := shrink D.M V y.val y.prop
  have : Nontrivial T.ring := nonempty D T hT
  have := compact (P := P)
  obtain ⟨B⟩ := exists_atlas P.p P.i (AlgebraicBundleClasses.test D T)
  obtain ⟨u,hu,_⟩ := AlgebraicBundleSmooth.unique D T B hD (Stalk.cut D.M hV t)
  let a := local_ D T B u
  have he : Presents a.asSection a := ⟨le_rfl,fun _ _ => rfl⟩
  have eq : a.openSet=T.U.val := SetLike.coe_injective (range_eq D T)
  refine ⟨a.openSet,eq.symm ▸ hT,eq.symm ▸ hV,a.asSection,fun x hx b => ?_⟩
  have h : Schemes.origin x ∈ T.U.val := eq ▸ hx
  obtain ⟨w,rfl⟩ := onto D T h
  refine (DFunLike.congr_fun (LocalClass.value a.asSection he (Schemes.specMap w)) b).trans ?_
  change B.value u (Schemes.specMap w) b=_
  rw [← hu,← D.eval,(D.dual _ b).restrict hV h,D.eval]
theorem surjective : Surjective ((realizes D hD).apply (V:=V)) := by
  intro t
  choose W hw i w hz using near D hD t
  let F := sourceSheaf (P := P)
  have he : F.presheaf.IsCompatible W w := by
    intro x y
    change LocalClass.restrict (w x) inf_le_left = LocalClass.restrict (w y) inf_le_right
    apply equal D hD
    intro a ha
    rw [restrict_value _ _ _ ha,restrict_value _ _ _ ha]
    exact LinearMap.ext fun b => (hz x a ha.1 b).trans (hz y a ha.2 b).symm
  obtain ⟨z,hu,_⟩ := F.existsUnique_gluing' W V (fun x => homOfLE (i x)) (RationalMorphism.covers W hw) w he
  let a : Section P.p P.i P.degree V := z
  refine ⟨a,AlgebraicBundleClasses.unique D a ((realizes D hD).evaluates a) ?_⟩
  intro x hx b
  let y : V := ⟨Schemes.origin x,hx⟩
  have h : LocalClass.restrict a (i y)=w y := hu y
  rw [← restrict_value a (i y) x (hw y),h,hz y x (hw y)]
end SharpPeriods.AlgebraicBundleIntrinsic


end

/-! ## The canonical comparison of sheaves is invertible -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleIntrinsic
open CategoryTheory AlgebraicGeometry
open AlgebraicBundle AlgebraicBundleClasses AlgebraicBundleSheet
open LocalPeriods LocalPeriods.LocalClass
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left]
    (D : GeometricPeriods.Image P) {V : X.left.Opens}
variable [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] (hD : RegularSingular D.F)
theorem bijective : Bijective ((realizes D hD).apply (V:=V)) := ⟨injective D hD,surjective D hD⟩
theorem invertible : IsIso (transform D (realizes D hD)) := by
  let u := transform D (realizes D hD)
  have : ∀V, IsIso (u.hom.app V) := by
    intro V
    let e := (Equiv.ofBijective _ (bijective D hD (V:=V.unop))).trans Equiv.ulift.{1,0}.symm
    exact ⟨e.toIso.inv,e.toIso.hom_inv_id,e.toIso.inv_hom_id⟩
  have : IsIso u.hom := NatIso.isIso_of_isIso_app _
  change IsIso u
  refine ⟨⟨inv u.hom⟩,?_,?_⟩
  · exact ObjectProperty.hom_ext _ (IsIso.hom_inv_id u.hom)
  · exact ObjectProperty.hom_ext _ (IsIso.inv_hom_id u.hom)
def iso : sourceSheaf (P:=P) ≅ targetSheaf D :=
  have := invertible D hD
  asIso (transform D (realizes D hD))
include hD in
theorem comparison : ∃! u : sourceSheaf (P:=P) ≅ targetSheaf D,Identifies D u.hom := by
  have h : Identifies D (iso D hD).hom := fun _ _ => (realizes D hD).evaluates _
  exact ⟨iso D hD,h,fun u hu => Iso.ext ((AlgebraicBundleClasses.comparison D hD).unique hu h)⟩
theorem canonical (d : ℤ) :
    ∃! u : sourceSheaf (P:=P) ≅ targetSheaf (GeometricGlobal.image P d),
      Identifies (GeometricGlobal.image P d) u.hom := comparison _ (GeometricGlobal.regular P d)
def Claims : Prop :=
  ∀ {X : Schemes.Space} [Smooth X.hom] (P : GeometricPeriods.Pair X)
    [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] [Smooth P.p.left] [Smooth (P.i ≫ P.p).left],
    (∀d,∃! u: sourceSheaf (P:=P) ≅ targetSheaf (GeometricGlobal.image P d),Identifies (GeometricGlobal.image P d) u.hom) ∧
    ∀(D : GeometricPeriods.Image P), RegularSingular D.F →
      ∃! u : sourceSheaf (P:=P) ≅ targetSheaf D,Identifies D u.hom
theorem verified : Claims := fun _ _ _ _ _ => ⟨canonical,fun D h => comparison D h⟩
end SharpPeriods.AlgebraicBundleIntrinsic
