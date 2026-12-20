module

public import PeriodAlgebraicBundleOrigin.Basic
public import PeriodAlgebraicBundleApproach
public import PeriodAlgebraicBundleRestriction
public import PeriodGeometricDiagram.Pull
public import PeriodGeometricComparison

@[expose] public section

/-! # Reading the dual in a chart along arbitrary maps of parameter rings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
def place : C(Pt K,Schemes.Point X) where
  toFun x := Op.point C.U (x.comp q)
  continuous_toFun := (Op.embedding C.U).continuous.comp (pre q).continuous
theorem enters (x : Pt K) : place C q x∈Op.locus C.U := Op.mem ..
abbrev identify := ∀x,Cycle S k x ≃ₗ[ℂ] AlgebraicBundle.Dual M (place C q x)
def family (v : identify C q S k) (g : DualSection M) : Section S k :=
  fun x => (v x).symm (g (place C q x))
structure Bond where
  covector : identify C q S k
  along : ∀ {O} (_ : IsOpen O) (g : DualSection M),AlgebraicBundle.Horizontal F O g →
    Parallel S (U ∩ (place C q ⁻¹' O)) k (family C q S k covector g)
namespace Bond
variable {C F q S k U} (H : Bond C F q S k U)
def row : Rows S k C.r := fun x => (H.covector x).trans (C.linear _ (enters C q x))
def solution (g : DualSection M) := family C q S k H.covector g
theorem link (g : DualSection M) (x : Pt K) :
    H.row x (H.solution g x) = C.linear _ (enters C q x) (g (place C q x)) :=
  congrArg (C.linear _ (enters C q x)) ((H.covector x).apply_symm_apply (g (place C q x)))
end Bond

end SharpPeriods.AlgebraicBundleOrigin


end

/-! ## Transport of horizontal coframes through a change of diagrams -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))
namespace Bond
variable {C F q S k U} (H : Bond C F q S k U)
    {B : Type} [CommRing B] [Algebra ℂ B] {T : Rings B G} {a : K →ₐ[ℂ] B}
    {u : AlgebraicBundleBase.Morphism a S T} (h : u.Cartesian)
    {V : Set (Pt B)} (hv : MapsTo (pre a) V U)
def pull : Bond C F (a.comp q) T k V where
  covector x := (GeometricDiagram.cycleMap h k x).trans (H.covector (pre a x))
  along {O} ho g hg x y γ ht := by
    apply (GeometricDiagram.pulled h γ _ _).mpr
    have eq (z : Pt B) :
        GeometricDiagram.cycleMap h k z
          (((GeometricDiagram.cycleMap h k z).trans (H.covector (pre a z))).symm (g (place C q (pre a z)))) =
            H.solution g (pre a z) := LinearEquiv.apply_symm_apply _ _
    change Related S _ k _ _
    have e := H.along ho g hg (pre a x) (pre a y) (γ.map (pre a).continuous)
      (fun i => ⟨hv (ht i).1,(ht i).2⟩)
    change Related S _ _ (H.solution g _) (H.solution g _) at e
    rw [← eq,← eq] at e
    exact e
theorem row_pull (x : Pt B) (v : Cycle T k x) :
    (H.pull h hv).row x v = H.row (pre a x) ((u.fiber x).betti k v) := rfl

variable [Algebra.FiniteType ℂ K] {E : S.Presentation} {w : S.H k} (Z : Origin S E w)
def origin (H : Bond C F q S k univ) : Bond C F q Z.T k {x | x Z.b≠0} where
  covector x := (Z.L x).trans (H.covector x)
  along {O} ho g hg x y γ ht := by
    refine Z.along γ (fun i => (ht i).1) _ _ ?_
    change Related S γ k (Z.L x ((Z.L x).symm _)) (Z.L y ((Z.L y).symm _))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact H.along ho g hg _ _ γ (fun i => ⟨mem_univ _,(ht i).2⟩)
theorem row_origin (H : Bond C F q S k univ) (x) (a : Cycle Z.T k x) :
    (origin Z H).row x a = H.row x (Z.L x a) := rfl
end Bond

end SharpPeriods.AlgebraicBundleOrigin


end

/-! ## Analytic solutions give continuous coframe values -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleOrigin
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport
open AlgebraicBundle AlgebraicBundleApproach ArithmeticPullback
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M) (F : Connection M)
    {K : Type} [CommRing K] [Algebra ℂ K] (q : C.ring →ₐ[ℂ] K) {G : Diagram.Shape}
    (S : Rings K G) (k : ℕ) (U : Set (Pt K))

theorem continuous_row {O} {g : DualSection M} (hg : AlgebraicBundle.Horizontal F O g)
    {x : Pt K} (hx : place C q x ∈ O) :
    ContinuousAt (fun y => C.linear _ (enters C q y) (g (place C q y))) x := by
  apply continuousAt_pi.mpr
  intro j
  obtain ⟨u⟩ := RationalMorphism.inverse C (pre q x)
  have cc : Continuous (RationalEtale.coords C.t) :=
    continuous_pi fun i => AffineRings.continuous_eval (C.t i)
  have h := ((RationalMorphism.equation C u hg hx j).1.continuousAt).comp cc.continuousAt
  have h' : ContinuousAt (RationalMorphism.read C g j) (pre q x) :=
    h.congr_of_eventuallyEq (u.left.mono fun _ e => congrArg (RationalMorphism.read C g j) e.symm)
  exact h'.comp (pre q).continuous.continuousAt

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
theorem initial (x : Schemes.Point X) (a : AlgebraicBundle.Dual M x) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ ∃ g : DualSection M, AlgebraicBundle.Horizontal F O g ∧ g x = a := by
  obtain ⟨A,hx,_⟩ := solutions F x univ_mem
  let v := (A.basis _ hx).symm a
  exact ⟨A.O,A.opened,hx,A.family v,A.flat v,(A.eqn x hx v).symm.trans ((A.basis x hx).apply_symm_apply _)⟩

variable {C F q S k U}
theorem Bond.behaves (H : Bond C F q S k univ) : Behaves S H.row := by
  intro x v
  obtain ⟨O,ho,hx,g,hg,e⟩ := initial F (place C q x) (H.covector x v)
  refine ⟨_,inter_mem univ_mem ((place C q).continuous.continuousAt (ho.mem_nhds hx)),
    H.solution g,?_,H.along ho g hg,?_⟩
  · change (H.covector x).symm (g (place C q x)) = _
    rw [e,LinearEquiv.symm_apply_apply]
  · simp_rw [H.link]
    exact continuous_row C F q hg hx

variable {P : GeometricPeriods.Pair X} (E : GeometricPeriods.Image P) (A : Chart E.M) (p : A.ring →ₐ[ℂ] K)
def bond (L : GeometricDiagram.Link S P.degree P.p P.i (place A p) U) :
    Bond A E.F p S P.degree U where
  covector x := (L.homology x).trans (E.dual _)
  along {O} ho g hg x y γ ht := by
    apply (L.travels γ (fun i => (ht i).1) _ _).mpr
    apply (E.travel_iff _ _ _).mpr
    have eq (z : Pt K) :
        E.dual _ (L.homology z (((L.homology z).trans (E.dual _)).symm (g (place A p z)))) =
        g (place A p z) := ((L.homology z).trans (E.dual _)).apply_symm_apply _
    unfold family
    rw [eq,eq]
    exact (RationalTransport.send ho hg (γ.map (place A p).continuous) (fun i => (ht i).2)).symm
end SharpPeriods.AlgebraicBundleOrigin
