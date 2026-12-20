module

public import PeriodDeligneFamilies
public import PeriodDeligneImages

@[expose] public section

/-! # Pullback of the intrinsic filtrations to the derived realization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRealizations
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open DeligneFamilies DeligneImages GeometricDiagram GeometricStrata RelativeBetti.Geometric
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i]
   {m:ℕ} {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
variable {L:Type} [CommRing L] [Algebra ℂ L] (g:affine L⟶affine K)
omit [Algebra.FiniteType ℂ K] in
theorem equality (x:DeligneAdapted.Point L) :
    spec K (x.comp (algebraMapOf g))=points g x := by
  change specMap (x.comp (algebraMapOf g))=specMap x ≫ g
  rw [spec_comp,spec_recover]

variable [Algebra.Smooth ℂ L] [Smooth (affine L).hom] [IsDomain L]
    (h:Supports p i (range g.left)) (P:Frame (data p i R k) (algebraMapOf g))
abbrev original (s:Schemes.Point (affine L)) := old (u:=algebraMapOf g) s
abbrev pull (s:Schemes.Point (affine L)) := (transferred (p:=p) (i:=i) (k:=k) (equality g) s).dualMap
abbrev link := AlgebraicBundleCech.link R p E k
abbrev image := DeligneImages.image P (link p i R E k) (equality g) h

theorem identifies (s:Schemes.Point (affine L)) :
    DeligneImages.identifies P (link p i R E k) (equality g) h s=pull p i k g s := by
  let x := original g s
  let U := AlgebraicBundleCech.linear R p E k x
  have a : (data p i R k x).cmp=U.symm.dualMap := DeligneFiberModels.equation p i x R E k
  rw [compares]
  apply LinearEquiv.ext;intro u
  change pull p i k g s (U.symm.dualMap ((data p i R k x).cmp.symm u))=pull p i k g s u
  rw [←a,LinearEquiv.apply_symm_apply]

def Captured :=
  GeometricPeriods.arithmetic (image p i R E k g h P) ∧
  (∀s:Schemes.Point (affine L),P.Adapts (FreeConnection.read s) ∧
     ∀w:Column L P.A.r,(image p i R E k g h P).identify.sectionClass (FreeConnection.section_ w) s=
       pull p i k g s (P.eval (FreeConnection.read s) w)) ∧
  (∀j t,Module.Free L (P.split.joint j t) ∧ Module.Free L
    (grade (P.split.joint j t) (P.split.joint (j-1) t⊔P.split.joint j (t+1)))) ∧
  ∀(δ:Derivation ℂ L L) (j t:ℤ) (v:Column L P.A.r),v∈P.split.joint j t →
      (connection P.A).apply δ v∈P.split.joint j (t-1)

end SharpPeriods.DeligneRealizations


end

/-! ## Regular algebraic sections on each smooth stratum -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRealizations
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open DeligneFamilies DeligneImages GeometricDiagram GeometricStrata RelativeBetti.Geometric
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i]
   {m:ℕ} {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
variable {L:Type} [CommRing L] [Algebra ℂ L] (g:affine L⟶affine K)
  [Algebra.Smooth ℂ L] [Smooth (affine L).hom] [IsDomain L]
  (h:Supports p i (range g.left)) (P:Frame (data p i R k) (algebraMapOf g))

theorem captured : Captured p i R E k g h P := by
  let Q := link p i R E k
  refine ⟨arithmetic P Q (equality g) h,fun s => ⟨P.fiber _,fun w => ?_⟩,fun j t => ?_,fun d j t _ a => P.derivative d j t a⟩
  · exact (class_eq P Q (equality g) h s w).trans
      (DFunLike.congr_fun (identifies p i R E k g h P s) (P.eval _ w))
  rw [←P.split.computes,←P.split.computes,←P.split.computes]
  exact ⟨P.split.free j t,P.split.grades j t⟩

def Pieces (T:Piece (affine K)) : Prop :=
  ∃(A:GeometricStrata.Site (affine K)) (_:Algebra.IsStandardSmooth ℂ A.R)
    (hs:Smooth A.space.hom) (u:Supports p i A.support),
    @GeometricStrata.Site.piece _ A hs=T ∧
    ∀n≤k,∃P:Frame (data p i R n) (algebraMapOf A.enter),Captured p i R E n A.enter u P

variable [Smooth p.left] [Smooth (i≫p).left]
theorem stratify : ∃D:Partition (affine K) univ,∀T∈D.pieces,Pieces p i R E k T := by
  obtain ⟨D,hD⟩ := DeligneFamilies.partition p i R k
  refine ⟨D,fun T t => ?_⟩
  obtain ⟨⟨A,hs,he,rfl,q⟩,v⟩ := hD T t
  have : Smooth (affine A.R).hom := hs
  have : Algebra.IsStandardSmooth ℂ A.R := he
  refine ⟨A,he,hs,v,rfl,fun n w => ?_⟩
  obtain ⟨P⟩ := get _ _ (q n w)
  exact ⟨P,captured p i R E n A.enter v P⟩

end SharpPeriods.DeligneRealizations


end

/-! ## The intrinsic result for all separated smooth pairs with pure fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneRealizations
open CategoryTheory AlgebraicGeometry Schemes
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative DeligneBasis
open DeligneAdapted (Column)
open DeligneFamilies DeligneImages GeometricDiagram GeometricStrata RelativeBetti.Geometric
open scoped AffineRings Schemes
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
   {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
   (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i]
   {m:ℕ} {C:Cover X m} (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains) (k:ℕ)
def Result :=
  ∃m,∃(C:Cover X m) (R:Regions C i) (E:AffineRings.Layout (R.covering p).cochains)
    (D:Partition (affine K) univ),∀T∈D.pieces,Pieces p i R E k T
theorem realize [Smooth p.left] [Smooth (i≫p).left] [IsSeparated p.left] : Result p i k := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : AlgebraicGeometry.IsNoetherian X.left := ⟨⟩
  obtain ⟨m,C,R,⟨E⟩⟩ := Schemes.finite_type p i
  exact ⟨m,C,R,E,stratify p i R E k⟩

structure Claims : Prop where
  stratified : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p:X⟶affine K) (i:Y⟶X) [IsClosedImmersion i.left] [PureAt p i]
    (k:ℕ) [Smooth p.left] [Smooth (i≫p).left] [IsSeparated p.left],Result p i k
theorem verified : Claims := ⟨@realize⟩

end SharpPeriods.DeligneRealizations
