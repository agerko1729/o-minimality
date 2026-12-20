module

public import PeriodDeligneSpread
public import PeriodGeometricDiagram.Pull

@[expose] public section

/-! # A bifiltered frame retaining the original Betti fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBasis
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative
open DeligneAdapted (Point Column)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
   (p:K→ₐ[ℂ]L)
variable [IsDomain L] [Algebra.Smooth ℂ L]
structure Frame where
  T : Rings L G
  [smooth : ∀i,Algebra.Smooth L (T.R i)]
  v : Morphism p S T
  cartesian : v.Cartesian
  I : ∀x,Input T B k x
  A : Ready T k
  E : T.Presentation
  compare : DeligneSpread.respects J v I
  split : Split (family A I E)
attribute [instance] Frame.smooth

theorem get (h:DeligneSpread.Model J p) : Nonempty (Frame J p) := by
  obtain ⟨T,v,_,_,t,I,A,E,c,d,⟨u⟩⟩ := h
  exact ⟨{T:=T,smooth:=t,v:=v,cartesian:=c,I:=I,A:=A,E:=E,compare:=d,split:=u}⟩

namespace Frame
variable {J p} (P:Frame J p) (x:Point L)
abbrev V := J (x.comp p)
abbrev cycle := GeometricDiagram.cycleMap P.cartesian k x
abbrev backward : dual P.T x k≃ₗ[ℂ](J (x.comp p)).V := (P.cycle x).symm.dualMap.trans (J (x.comp p)).cmp
abbrev exchange : (P.I x).V ≃ₗ[ℂ] (J (x.comp p)).V := (P.I x).cmp.symm.trans (P.backward x)
abbrev frame := (vectors P.A x).trans (P.backward x)
abbrev eval (v:Column L P.A.r) := P.frame x (DeligneAdapted.read x v)

theorem identity (u:(P.I x).V) :
    (P.exchange x u∈(J (x.comp p)).L ↔ u∈(P.I x).L) ∧
    (∀i,P.exchange x u∈(J (x.comp p)).M.W i ↔ u∈(P.I x).M.W i) ∧
    (∀i,P.exchange x u∈(J (x.comp p)).M.F i ↔ u∈(P.I x).M.F i) := by
  let b := (P.cycle x).symm.dualMap ((P.I x).cmp.symm u)
  have h : DeligneSpread.pull P.v x k b=(P.I x).cmp.symm u := by
    apply LinearMap.ext;intro c
    exact congrArg ((P.I x).cmp.symm u) ((P.cycle x).symm_apply_apply c)
  have w := P.compare x b
  dsimp only at w
  rw [h,LinearEquiv.apply_symm_apply] at w
  exact w

theorem matching (v:Column L P.A.r) :
    P.exchange x ((family P.A P.I P.E).eval x v)=P.eval x v := by
  change P.backward x ((P.I x).cmp.symm ((P.I x).cmp _))=_
  rw [LinearEquiv.symm_apply_apply];rfl
end Frame

end SharpPeriods.DeligneBasis


end

/-! ## The same frame gives the original Hodge flags and their derivatives -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBasis
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative
open DeligneAdapted (Point Column)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
   (p:K→ₐ[ℂ]L)
open DeligneBiflag
namespace Frame
variable {J p} [IsDomain L] [Algebra.Smooth ℂ L] (P:Frame J p)
def Adapts (x:Point L) : Prop :=
  ∃C:Module.Basis (Fin P.A.r) ℂ (J (x.comp p)).V,
    (∀i,C i=P.eval x (P.split.B i)) ∧ Adapted C P.split.w P.split.f (J (x.comp p)).M.W (J (x.comp p)).M.F

theorem induces (x:Point L) (u:(P.I x).V) (j t:ℤ) :
    P.exchange x u∈(J (x.comp p)).M.W j⊓(J (x.comp p)).M.F t ↔ u∈(P.I x).M.W j⊓(P.I x).M.F t :=
  and_congr ((P.identity x u).2.1 j) ((P.identity x u).2.2 t)

theorem fiber (x:Point L) : P.Adapts x := by
  obtain ⟨D,hD,tD⟩ := P.split.fiber x
  change Module.Basis (Fin P.A.r) ℂ (P.I x).V at D
  let e := P.exchange x
  let C := D.map e
  refine ⟨C,fun i => (Module.Basis.map_apply D e i).trans ((congrArg e (hD i)).trans (P.matching x _)),?_⟩
  intro j t
  have w : (J (x.comp p)).M.W j⊓(J (x.comp p)).M.F t=
      ((P.I x).M.W j⊓(P.I x).M.F t).map e.toLinearMap := by
    apply le_antisymm
    · intro y hy
      obtain ⟨z,rfl⟩ := e.surjective y
      exact ⟨z,(P.induces x z j t).mp hy,rfl⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (P.induces x z j t).mpr hz
  have s : (P.I x).M.W j⊓(P.I x).M.F t=Submodule.span ℂ (D '' pick P.split.w P.split.f j t) := tD j t
  rw [w,s,Submodule.map_span,←image_comp,show e.toLinearMap ∘ D=C from funext fun l => (Module.Basis.map_apply D e l).symm]

theorem membership (j t:ℤ) (v:Column L P.A.r) :
    v∈P.split.joint j t ↔ ∀x:Point L,P.eval x v∈(J (x.comp p)).M.W j⊓(J (x.comp p)).M.F t := by
  rw [←P.split.computes,P.split.equivalent]
  refine forall_congr' fun x => ?_
  rw [←P.matching]
  exact (P.induces x _ j t).symm

theorem derivative (δ:Derivation ℂ L L) (j t:ℤ) {v:Column L P.A.r} (h:v∈P.split.joint j t) :
    (connection P.A).apply δ v∈P.split.joint j (t-1) := by
  rw [←P.split.computes] at h ⊢
  exact ⟨stable P.A δ B j _ h.1,transverse P.A δ t _ h.2⟩
end Frame

end SharpPeriods.DeligneBasis


end

/-! ## Incoming algebraic classes and ordinary integration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneBasis
open AlgebraicBundleDiagram AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization
open DeligneGeneric DeligneGeometry DeligneCoherence DeligneRelative
open DeligneAdapted (Point Column)
open scoped AffineRings
variable {K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
   {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
   (p:K→ₐ[ℂ]L)
namespace Frame
variable {J p} [IsDomain L] [Algebra.Smooth ℂ L] (P:Frame J p)
abbrev represent (u:S.H k) := (AlgebraicBundleRealization.basis P.A).symm (P.v.coho k u)
theorem incoming [Algebra.FiniteType ℂ K] (E:S.Presentation) (u:S.H k) (x:Point L) :
    P.eval x (P.represent u)=(J (x.comp p)).cmp (AlgebraicBundlePeriod.period S E (x.comp p) k u) := by
  have r : vectors P.A x (DeligneAdapted.read x (P.represent u))=
      AlgebraicBundlePeriod.period P.T P.E x k (P.v.coho k u) := by
    rw [DeligneGeneric.value,represent,LinearEquiv.apply_symm_apply]
    exact (LinearMap.ext (AlgebraicBundlePeriod.realize P.T P.E P.A x _)).symm
  change (J _).cmp ((P.cycle x).symm.dualMap (vectors P.A x (DeligneAdapted.read x (P.represent u))))=_
  rw [r]
  apply congrArg (J (x.comp p)).cmp
  apply LinearMap.ext
  intro b
  exact (AlgebraicBundlePeriod.natural S E P.E P.v x k u ((P.cycle x).symm b)).trans
    (congrArg (AlgebraicBundlePeriod.period S E (x.comp p) k u) ((P.cycle x).apply_symm_apply b))
end Frame

structure Claims : Prop where
  original : ∀{K L:Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {G:Diagram.Shape} {S:Rings K G} {B:Levels G} {k:ℕ} (J:∀x,Input S B k x)
    (p:K→ₐ[ℂ]L) [IsDomain L] [Algebra.Smooth ℂ L] [Algebra.FiniteType ℂ K],
    DeligneSpread.Model J p → ∃P:Frame J p,(∀x,P.Adapts x) ∧
    (∀(E:S.Presentation) (u:S.H k) x,
      P.eval x (P.represent u)=(J (x.comp p)).cmp (AlgebraicBundlePeriod.period S E (x.comp p) k u)) ∧
    ∀(δ:Derivation ℂ L L) (j t:ℤ) (v:Column L P.A.r),v∈P.split.joint j t →
      (connection P.A).apply δ v∈P.split.joint j (t-1)
theorem verified : Claims where
  original J p _ _ _ h :=
    let P := (get J p h).some
    ⟨P,P.fiber,P.incoming,fun d j t _ a => P.derivative d j t a⟩

end SharpPeriods.DeligneBasis
