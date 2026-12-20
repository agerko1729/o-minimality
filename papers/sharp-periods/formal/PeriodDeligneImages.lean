module

public import PeriodDeligneBasis
public import PeriodGeometricDirect.Equation

@[expose] public section

/-! # A derived arithmetic realization retaining both algebraic flags -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneImages
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open GeometricDiagram GeometricStrata
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
  {u:K→ₐ[ℂ]L} (P:Frame J u)
  {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
  {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
  {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
  (h:RelativeBetti.Geometric.Supports p i (range g.left))
abbrev link : Link P.T k p i (points g) univ :=
  (Q.pull P.cartesian (W:=univ) (fun _ _ => mem_univ _)).relabel (points g) e
abbrev basis : GeometricDirect.Basis p i k g :=
  {shape:=G,ring:=P.T,deRham:=P.A,betti:=link P Q e}
abbrev image := (basis P Q e).image h GeometricDirect.gaussManin
theorem arithmetic : GeometricPeriods.arithmetic (image P Q e h) :=
  (basis P Q e).arithmetic h GeometricDirect.gaussManin

abbrev old (s:Schemes.Point (affine L)) := (FreeConnection.read s).comp u
abbrev point (s:Schemes.Point (affine L)) := ((link P Q e).changed h).point s
abbrev fromBase (s:Schemes.Point (affine L)) :=
  (point P Q e h s).symm.trans (P.cycle (FreeConnection.read s))
abbrev identifies (s:Schemes.Point (affine L)) : (J (old (u:=u) s)).V ≃ₗ[ℂ] (change p i k g h).space.V k s :=
  (J _).cmp.symm.trans (fromBase P Q e h s).dualMap

theorem formula (s:Schemes.Point (affine L)) (w:Column L P.A.r) (b:(change p i k g h).cycles s) :
    (image P Q e h).period (FreeConnection.section_ w) s b=
       identifies P Q e h s (P.eval (FreeConnection.read s) w) b := by
  let T := (link P Q e).changed h
  have a := (T.basis P.A (connection P.A) (GeometricDirect.gaussManin P.A).2).global P.A.n s b w
  let x := FreeConnection.read s
  let c := (point P Q e h s).symm b
  let z := vectors P.A x (DeligneAdapted.read x w)
  let f := (P.cycle x).symm.dualMap z
  have t : z c=f (P.cycle x c) := congrArg z ((P.cycle x).symm_apply_apply c).symm
  have d : f (P.cycle x c)=identifies P Q e h s (P.eval x w) b :=
    DFunLike.congr_fun ((J (x.comp u)).cmp.symm_apply_apply f).symm (P.cycle x c)
  exact a.trans (t.trans d)


end SharpPeriods.DeligneImages


end

/-! ## The comparison is the geometric pullback of relative classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneImages
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open GeometricDiagram GeometricStrata
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
  {u:K→ₐ[ℂ]L} (P:Frame J u)
  {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
  {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
  {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
  (h:RelativeBetti.Geometric.Supports p i (range g.left))
omit [CompactSpace T.left] [LocallyOfFiniteType T.hom] [CompactSpace X.left] [LocallyOfFiniteType X.hom]
  [IsClosedImmersion i.left] in
theorem transport {s t:Schemes.Point T} (a:s=t) (b:betti p i s k) (c:betti p i t k)
    (r:HEq b c) : move p i k a b=c := by subst t;exact eq_of_heq r

omit [CompactSpace T.left] [LocallyOfFiniteType T.hom] [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom] in
include e in
theorem same (s:Schemes.Point (affine L)) : f (old (u:=u) s)=along g s :=
  (e (FreeConnection.read s)).trans (congrArg (along g) (spec_read s))
abbrev transferred (s:Schemes.Point (affine L)) :=
  (lin p i k g s).trans (move p i k (same e s)).symm

theorem fromBase_eq (s:Schemes.Point (affine L)) :
    (fromBase P Q e h s).trans (Q.homology _) = transferred (p:=p) (i:=i) (k:=k) e s := by
  let U := link P Q e
  let x := FreeConnection.read s
  let a : ∀t:Schemes.Point T,betti p i t k→(Σy:Schemes.Point T,↥(betti p i y k)) := fun t b => ⟨t,b⟩
  apply LinearEquiv.ext
  intro b
  let c := (point P Q e h s).symm b
  let d := Q.homology (x.comp u) (P.cycle x c)
  have r := U.evaluation h a s c
  have q : a _ (lin p i k g s b)=a _ d := by
    exact ((congrArg (fun y => a _ (lin p i k g s y))
      ((point P Q e h s).apply_symm_apply b).symm).trans r).trans (moved a (e x) d)
  have m : move p i k (same e s) d=lin p i k g s b :=
    transport (same e s) _ _ (Sigma.mk.inj q.symm).2
  exact (move p i k (same e s)).eq_symm_apply.mpr m

theorem compares (s:Schemes.Point (affine L)) : identifies P Q e h s=
    ((J (old (u:=u) s)).cmp.symm.trans (Q.homology _).symm.dualMap).trans
      (transferred (p:=p) (i:=i) (k:=k) e s).dualMap := by
  rw [←fromBase_eq P Q e h]
  apply LinearEquiv.ext;intro v
  apply LinearMap.ext;intro b
  exact congrArg ((J (old (u:=u) s)).cmp.symm v) ((Q.homology _).symm_apply_apply (fromBase P Q e h s b)).symm

end SharpPeriods.DeligneImages


end

/-! ## The direct image comparison on algebraic sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneImages
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open GeometricDiagram GeometricStrata
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
  {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
  {u:K→ₐ[ℂ]L} (P:Frame J u)
  {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
  {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
  {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
  (h:RelativeBetti.Geometric.Supports p i (range g.left))
abbrev paired (s:Schemes.Point (affine L)) (w:Column L P.A.r) :=
   (image P Q e h).identify.sectionClass (FreeConnection.section_ w) s
theorem class_eq (s:Schemes.Point (affine L)) (w:Column L P.A.r) :
    paired P Q e h s w=identifies P Q e h s (P.eval (FreeConnection.read s) w) :=
  LinearMap.ext (formula P Q e h s w)

def Realized :=
  GeometricPeriods.arithmetic (image P Q e h) ∧ ∀s:Schemes.Point (affine L),
    identifies P Q e h s=
      ((J (old (u:=u) s)).cmp.symm.trans (Q.homology _).symm.dualMap).trans
        (transferred (p:=p) (i:=i) (k:=k) e s).dualMap ∧
    ∀w:Column L P.A.r,paired P Q e h s w=identifies P Q e h s (P.eval (FreeConnection.read s) w)

theorem realizes : Realized P Q e h := ⟨arithmetic P Q e h,fun s => ⟨compares P Q e h s,class_eq P Q e h s⟩⟩

structure Claims : Prop where
  comparison : ∀{K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [IsDomain L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} {J:∀x,Input S B k x}
    {u:K→ₐ[ℂ]L} (P:Frame J u)
    {T X Y:Space} [LocallyOfFiniteType T.hom] [CompactSpace T.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] {p:X⟶T} {i:Y⟶X} [IsClosedImmersion i.left]
    {f:C(DeligneAdapted.Point K,Schemes.Point T)} (Q:Link S k p i f univ)
    {g:affine L⟶T} (e:∀x:DeligneAdapted.Point L,f (x.comp u)=points g x)
    (h:RelativeBetti.Geometric.Supports p i (range g.left)),Realized P Q e h
theorem verified : Claims := ⟨@realizes⟩

end SharpPeriods.DeligneImages
