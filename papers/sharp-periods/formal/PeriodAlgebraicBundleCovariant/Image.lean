module

public import PeriodAlgebraicBundleCovariant.Operators
public import PeriodTensorConnection.Projective

@[expose] public section

/-! # A differential submodule of a finite connection is a direct summand -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCovariant
namespace Stable
variable {K Y T : Type} [CommRing K] [Algebra ℂ K] [AddCommGroup Y] [Module K Y]
  [AddCommGroup T] [Module K T]
  (F : FormalConnection.Flat K Y) (I : Submodule K Y)
  (h : ∀d y,y∈I → F.apply d y∈I)
def sub (d : Derivation ℂ K K) : I →+ I where
  toFun y := ⟨F.apply d y.val,h _ _ y.prop⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' y z := Subtype.ext (map_add (F.apply d) y.val z.val)
def action : FormalConnection.Flat K I where
  apply := {
    toFun := sub F I h
    map_add' d e := AddMonoidHom.ext fun y => Subtype.ext (DFunLike.congr_fun (map_add F.apply d e) y.val)
    map_smul' b d := AddMonoidHom.ext fun y => Subtype.ext (DFunLike.congr_fun (map_smul F.apply b d) y.val) }
  leibniz d b y := Subtype.ext (F.leibniz d b y.val)
  bracket d e f he y := Subtype.ext (F.bracket d e f he y.val)

def diff (d : Derivation ℂ K K) : (Y ⧸ I) →+ (Y ⧸ I) :=
  QuotientAddGroup.map I.toAddSubgroup I.toAddSubgroup (F.apply d) (h d)
theorem eval (d : Derivation ℂ K K) (y : Y) :
    diff F I h d (I.mkQ y) = I.mkQ (F.apply d y) := rfl
def descend : Derivation ℂ K K →ₗ[K] ((Y ⧸ I) →+ (Y ⧸ I)) where
  toFun := diff F I h
  map_add' d e := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨y,rfl⟩ := I.mkQ_surjective x
    rw [AddMonoidHom.add_apply,eval,eval,eval,map_add,AddMonoidHom.add_apply,map_add]
  map_smul' b d := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨y,rfl⟩ := I.mkQ_surjective x
    rw [AddMonoidHom.smul_apply,eval,eval,map_smul,AddMonoidHom.smul_apply,map_smul,RingHom.id_apply]

def quotient : FormalConnection.Flat K (Y ⧸ I) where
  apply := descend F I h
  leibniz d b x := by
    obtain ⟨y,rfl⟩ := I.mkQ_surjective x
    change diff F I h d (b • I.mkQ y) = d b • I.mkQ y + b • diff F I h d (I.mkQ y)
    rw [← map_smul,eval,eval,F.leibniz,map_add,map_smul,map_smul]
  bracket d e f hf x := by
    obtain ⟨y,rfl⟩ := I.mkQ_surjective x
    change diff F I h f (I.mkQ y) = diff F I h d (diff F I h e (I.mkQ y)) - diff F I h e (diff F I h d (I.mkQ y))
    simp only [eval,F.bracket d e f hf,map_sub]

def Split (L : T →ₗ[K] Y) : Prop :=
  Module.Finite K L.range ∧ Module.Projective K L.range ∧ Module.Projective K (Y ⧸ L.range) ∧
    ∃ g : Y →ₗ[K] T, (∀x,L (g (L x))=L x) ∧ (∀y,g (L (g y))=g y)

theorem split [Module.Finite K Y] [Algebra.Smooth ℂ K] {n : ℕ} (B : Coframe.Coordinates ℂ K (Fin n))
    (L : T →ₗ[K] Y) (h : ∀d y,y∈L.range → F.apply d y∈L.range) : Split L := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  have := TensorConnection.projective B (action F L.range h)
  have := TensorConnection.projective B (quotient F L.range h)
  let I := L.range
  obtain ⟨e,he⟩ := L.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  obtain ⟨t,ht⟩ := I.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr I.mkQ_surjective)
  let m := LinearMap.id - t.comp I.mkQ
  have hm (x) : m x ∈ I := by
    rw [← Submodule.ker_mkQ I]
    change I.mkQ (x - t (I.mkQ x))=0
    rw [map_sub,show I.mkQ (t (I.mkQ x))=I.mkQ x from DFunLike.congr_fun ht _,sub_self]
  let p := m.codRestrict I hm
  have hp (x : I) : p x.val=x := by
    apply Subtype.ext
    change x.val - t (I.mkQ x.val)=x.val
    rw [show I.mkQ x.val=0 from (Submodule.Quotient.mk_eq_zero I).mpr x.prop,map_zero,sub_zero]
  have he' (x : I) : L (e x)=x.val := congrArg Subtype.val (DFunLike.congr_fun he x)
  refine ⟨inferInstance,inferInstance,inferInstance,e.comp p,?_,?_⟩
  · intro x
    change L (e (p (L.rangeRestrict x).val)) = L x
    rw [hp,he']
    rfl
  intro y
  change e (p (L (e (p y))))=e (p y)
  rw [he',hp]
end Stable
end SharpPeriods.AlgebraicBundleCovariant


end

/-! ## Differential identification of the effective quotient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCovariant
namespace Stable
variable {K Y T : Type} [CommRing K] [Algebra ℂ K] [AddCommGroup Y] [Module K Y]
  [AddCommGroup T] [Module K T]
  (F : FormalConnection.Flat K Y) (H : FormalConnection.Flat K T) (L : T →ₗ[K] Y)
  (h : ∀d y,y∈L.range → F.apply d y∈L.range)
  (s : ∀d y,y∈L.ker → H.apply d y∈L.ker)
theorem equivariant (e : ∀d y, F.apply d (L y)=L (H.apply d y)) (d : Derivation ℂ K K) (w) :
    (action F _ h).apply d (L.quotKerEquivRange w) =
      L.quotKerEquivRange ((quotient H _ s).apply d w) := by
  obtain ⟨u,rfl⟩ := L.ker.mkQ_surjective w
  exact Subtype.ext (e d u)
end Stable
end SharpPeriods.AlgebraicBundleCovariant


end

/-! ## Exact image and kernel of the intrinsic comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCovariant
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
section
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules

theorem invariant (d : Derivation ℂ C.ring C.ring) (y : C.sections)
    (h : y ∈ (sections D C A hD).range) : (D.F.affine C.U).apply d y ∈ (sections D C A hD).range := by
  obtain ⟨w,rfl⟩ := h
  exact ⟨(gauss D C A).apply d w,(covariant D C A hD d w).symm⟩

theorem preserved (d : Derivation ℂ C.ring C.ring) (w : A.Classes P.degree)
    (h : w ∈ (sections D C A hD).ker) : (gauss D C A).apply d w ∈ (sections D C A hD).ker := by
  rw [LinearMap.mem_ker,← covariant,LinearMap.mem_ker.mp h,map_zero]

abbrev effective := (sections D C A hD).quotKerEquivRange
abbrev quotient := Stable.quotient (gauss D C A) (sections D C A hD).ker (preserved D C A hD)
abbrev image := Stable.action (D.F.affine C.U) (sections D C A hD).range (invariant D C A hD)

theorem induced (d : Derivation ℂ C.ring C.ring) (w) :
    (image D C A hD).apply d (effective D C A hD w) =
      effective D C A hD ((quotient D C A hD).apply d w) :=
  Stable.equivariant _ _ _ _ _ (covariant D C A hD) d w
theorem split : Stable.Split (sections D C A hD) := by
  have : Module.Finite C.ring C.sections := Module.Finite.of_basis C.frame
  exact Stable.split (D.F.affine C.U) (coordinates D C) _ (invariant D C A hD)

theorem same (w z : A.Classes P.degree) :
    sections D C A hD w = sections D C A hD z ↔ ∀x:Pt C.ring,A.value w (Schemes.specMap x)=A.value z (Schemes.specMap x) := by
  constructor
  · intro e x
    apply LinearMap.ext
    intro b
    exact (period D C A hD w x b).symm.trans ((congrArg (fun v => D.period v (base D C x) b) e).trans (period D C A hD z x b))
  intro h
  exact AlgebraicBundleSmooth.separates D C A w (period D C A hD w)
    (fun x b => (period D C A hD z x b).trans (DFunLike.congr_fun (h x).symm b))

end
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [IsDomain C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules

abbrev finite := AlgebraicBundleOrigin.finite (terms A) (layout A)
attribute [local instance] finite
open AlgebraicBundleHorizontal (Patch)
variable {N : ℕ} (M : DiagramCover.Resolution (terms A) N) (B : DiagramStack.Layout (terms A) M) (hk : P.degree+2 ≤ N)
open AlgebraicBundleRealization.Coordinates (old)
attribute [local instance] AlgebraicBundleOrigin.smooth_away
abbrev compare (Z : Patch B P.degree) :=
  LinearEquiv.ofBijective ((Z.model hk (model D C A hD)).map (old (coordinates D C) Z.b))
    (Z.bijective hk (model D C A hD) (coordinates D C))
def request (Z : Patch B P.degree) (u : C.sections) : Z.T.H P.degree :=
  (compare D C A hD M B hk Z).symm (Schemes.localize Z.b ∘ C.frame.equivFun u)

theorem criterion (Z : Patch B P.degree) (w : A.Classes P.degree) (u : C.sections) :
    sections D C A hD w = u ↔ Z.lift (reduction D C A w) = request D C A hD M B hk Z u := by
  let J := compare D C A hD M B hk Z
  rw [← C.frame.equivFun.injective.eq_iff,← J.injective.eq_iff]
  change _ ↔ J (Z.lift _) = J (J.symm _)
  rw [LinearEquiv.apply_symm_apply]
  have e : J (Z.lift (reduction D C A w)) = Schemes.localize Z.b ∘ C.frame.equivFun (sections D C A hD w) := by
    change _ = Schemes.localize Z.b ∘ C.frame.equivFun (C.frame.equivFun.symm _)
    rw [LinearEquiv.apply_symm_apply]
    exact Z.value hk (model D C A hD) (coordinates D C) _
  rw [e]
  exact ⟨fun h => by rw [h],fun h => funext fun j => AlgebraicBundleCoherent.Model.embeds Z.ne (congrFun h j)⟩

theorem obstruction (Z : Patch B P.degree) (u : C.sections) :
    u ∈ (sections D C A hD).range ↔ ∃w,Z.lift (reduction D C A w) = request D C A hD M B hk Z u :=
  exists_congr fun w => criterion D C A hD M B hk Z w u

include hk in
theorem kernel (Z : Patch B P.degree) (w : A.Classes P.degree) :
    w ∈ (sections D C A hD).ker ↔ Z.lift (reduction D C A w) = 0 := by
  rw [LinearMap.mem_ker,criterion D C A hD M B hk Z]
  unfold request
  rw [map_zero,show Schemes.localize Z.b ∘ (0 : Fin C.r → C.ring)=0 from funext fun _ => map_zero _,map_zero]

end SharpPeriods.AlgebraicBundleCovariant


end

/-! ## Local representatives of the comparison on all opens -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCovariant
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech AlgebraicBundleBase
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
open AlgebraicBundle GeometricDiagram AlgebraicBundleClasses
open AlgebraicBundleSmooth (data coordinates computes)
variable {X : Schemes.Space} [Smooth X.hom] {P : GeometricPeriods.Pair X}
    (D : GeometricPeriods.Image P) (C : Chart D.M) [Nontrivial C.ring]
    (A : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D C)) (hD : RegularSingular D.F)
attribute [local instance] AlgebraicBundleSmooth.modules

open LocalPeriods LocalPeriods.LocalClass
open AlgebraicBundleIntrinsic (local_)
variable [LocallyOfFiniteType P.p.left] [IsSeparated P.p.left] {V : X.left.Opens}
    (z : Section P.p P.i P.degree V) (w : A.Classes P.degree)
    (hz : Presents z (local_ D C A w)) (h : C.U.val ≤ V)
include hz in
theorem localizes :
    Stalk.cut D.M h ((realizes D hD).apply z) = sections D C A hD w := by
  apply AlgebraicBundleSmooth.separates D C A w _ (period D C A hD w)
  intro x b
  have hv := cut D z ((realizes D hD).evaluates z) h (base D C x) (AlgebraicBundleOrigin.enters _ _ x) b
  exact hv.trans (DFunLike.congr_fun (LocalClass.value z hz (Schemes.specMap x)) b)

include hz in
theorem germ (d : Derivation ℂ C.ring C.ring) :
    (D.F.affine C.U).apply d (Stalk.cut D.M h ((realizes D hD).apply z)) =
      sections D C A hD ((gauss D C A).apply d w) := by
  rw [localizes D C A hD z w hz h,covariant]

set_option maxHeartbeats 800000 in
theorem near (u : V) :
    ∃ (T : Chart D.M) (_ : Nontrivial T.ring) (h : T.U.val≤V),u.val ∈ T.U.val ∧
    ∃ (B : LocalPeriods.Atlas P.p P.i (AlgebraicBundleClasses.test D T)) (w : B.Classes P.degree),
      Presents z (local_ D T B w) ∧
      Stalk.cut D.M h ((realizes D hD).apply z) = sections D T B hD w ∧
      ∀ d, (D.F.affine T.U).apply d (Stalk.cut D.M h ((realizes D hD).apply z)) =
        sections D T B hD ((gauss D T B).apply d w) := by
  obtain ⟨a,ha,hv⟩ := LocalClass.neighborhood z u
  obtain ⟨T,hT,hTa⟩ := shrink D.M a.openSet u.val ha
  have : Nontrivial T.ring := nonempty D T hT
  have := AlgebraicBundleIntrinsic.compact (P := P)
  obtain ⟨B⟩ := exists_atlas P.p P.i (AlgebraicBundleClasses.test D T)
  obtain ⟨w,he⟩ := AlgebraicBundleIntrinsic.presents D T B z a hv hTa
  have hV : T.U.val≤V := fun _ hx => hv.choose (hTa hx)
  exact ⟨T,inferInstance,hV,hT,B,w,he,localizes D T B hD z w he hV,germ D T B hD z w he hV⟩
end SharpPeriods.AlgebraicBundleCovariant
