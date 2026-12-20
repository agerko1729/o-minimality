module

public import PeriodBoundaryOverlap.Lifts

@[expose] public section

/-!
# Global criteria for logarithmic presentations on proper schemes
-/

namespace SharpPeriods.BoundaryOverlap

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundaryCrossings

set_option autoImplicit false

noncomputable section

/-!
## Meromorphic field-point lifting and power changes
-/

section d26above

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (i:Z⟶X)(j:Z⟶Y)

open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN centers)
open RelativeBetti.Monodromy (punctured)
omit [Smooth X.hom] in
def Lifts := ∀a:FieldPoint X K,∃(e:ℕ)(_ : NeZero e)(b:FieldPoint Z K),b ≫ i=Schemes.specMap (cover e).field ≫ a
omit [Smooth X.hom] in
theorem reflexive : Lifts (𝟙 X) := fun _=>⟨1,inferInstance,_,Category.comp_id _⟩

def Weights := ∀(c:ℝ)(f:C(punctured c,Schemes.Point X)),Meromorphic f → BoundaryMixed.C2 T f

include h
theorem field_tests :
    (BoundaryMixed.MeromorphicTest T D ↔ ∀(J:AlgebraicBundle.Chart D.image.M)a,GoodF T D J a) ∧
    (Weights T ↔ ∀(J:AlgebraicBundle.Chart D.image.M)a,GoodN T D J a) := by
  have localize (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K) :
      ∃(c:ℝ)(f:C(punctured c,Schemes.Point X)),Meromorphic f ∧
        (BoundaryMixed.C1 T D f ↔ GoodF T D J a) ∧ (BoundaryMixed.C2 T f ↔ GoodN T D J a) := by
    obtain ⟨G,rfl⟩ := models a
    obtain ⟨t,f,hf⟩ := (BoundaryMixed.represent J.U G).exists
    have hv : Near f J.U G := .of_forall fun z hz=>hf ⟨z,hz⟩
    exact ⟨t,f,⟨_,_,hv⟩,BoundaryNearby.disc T D h J G f hv⟩
  refine ⟨⟨fun hs J a=>?_,fun hs b f hf=>?_⟩,⟨fun hs J a=>?_,fun hs b f hf=>?_⟩⟩
  · obtain ⟨t,f,hf,hg,_⟩ := localize J a
    exact hg.mp (hs t f hf)
  · obtain ⟨J,G,hg⟩ := BoundaryMixed.chart D.image hf
    exact (BoundaryNearby.disc T D h J G f hg).1.mpr (hs J _)
  · obtain ⟨t,f,hf,_,hg⟩ := localize J a
    exact hg.mp (hs t f hf)
  obtain ⟨J,G,hg⟩ := BoundaryMixed.chart D.image hf
  exact (BoundaryNearby.disc T D h J G f hg).2.mpr (hs J _)

theorem ramify (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)(e:ℕ)[NeZero e] :
    (GoodF T D J a ↔ GoodF T D J ((cover e).field.comp a)) ∧
    (GoodN T D J a ↔ GoodN T D J ((cover e).field.comp a)) := by
  refine ⟨?_,?_⟩
  · rw [←BoundaryNearby.freeness T D h,←BoundaryNearby.freeness T D h,BoundaryMixed.changed T D J h a (cover e)]
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨t,f,hf⟩ := (BoundaryMixed.represent J.U G).exists
  have hv : Near f J.U G := .of_forall fun z hz=>hf ⟨z,hz⟩
  have hw := BoundaryInvariance.near (cover e) f (AdmissibleBetti.power t (NeZero.pos e)) hv (fun _=>rfl)
  rw [←BoundaryInvariance.changed,←(BoundaryNearby.disc T D h J G f hv).2,←(BoundaryNearby.disc T D h J _ _ hw).2]
  exact (AdmissibleBetti.ramify f (BoundaryMixed.admissibleWeights T h) ⟨_,_,hv⟩ (NeZero.pos e)).symm

end d26above

/-!
## Pullback of both admissibility tests to a proper logarithmic presentation
-/

section d26compact

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (i:Z⟶X)(j:Z⟶Y)
open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN centers)
open RationalEtale (Pt)
variable {T D i j} (𝓤:Set (Patch T D i j))

def Covers := ∀y∈closure (range j.left),∃U∈𝓤,y∈range U.u.left
def Ranks := ∀U∈𝓤,∀x:Pt U.R,U.M.Ranks x
def Cones := ∀U∈𝓤,∀x:Pt U.R,U.M.Cone x (centers T)
def Reads (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)
    (U:Patch T D i j)(p:DiscPoint U.R)(m:Fin U.n→ℕ) :=
  (GoodF T D J a ↔ U.M.Stable p) ∧
  (GoodN T D J a ↔ U.M.Logarithm (center p) m (centers T))

include h in
theorem Patch.read (U:Patch T D i j)(p:DiscPoint U.R)(m:Fin U.n→ℕ)(hm:U.M.toSystem.Order m p) :
    ∃(b:FieldPoint Z K)(J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K),
      b ≫ j=Schemes.specMap (puncture p) ≫ U.u ∧ b ≫ i=FieldPoint.ofMap J.U a ∧ Reads J a U p m := by
  obtain ⟨b,J,a,hj,hi,⟨g⟩⟩ := U.identifies _ ((U.M.toSystem.orders p).mpr ⟨m,hm⟩)
  have ht := (realized T D h J a U.M hm g).2.2
  exact ⟨b,J,a,hj,hi,(BoundaryNearby.freeness T D h J a).symm.trans ht.1,ht.2⟩

include h in
theorem necessary :
    (BoundaryMixed.MeromorphicTest T D → Ranks 𝓤) ∧ (Weights T → Cones 𝓤) := by
  constructor
  · intro hF U _ x
    let m := fun i=>if x (U.M.den i)=0 then 1 else 0
    have hm : U.M.toSystem.Contact x m := by intro i;unfold m;split <;> simp_all
    refine (U.M.detects x m hm).mpr fun p _ hp=>?_
    obtain ⟨_,J,a,_,_,hh⟩ := U.read h p m hp
    exact hh.1.mp ((field_tests T D h).1.mp hF J a)
  intro hN U _ x m hm
  obtain ⟨p,rfl,hp⟩ := U.M.toSystem.realize x m hm
  obtain ⟨_,J,a,_,_,hh⟩ := U.read h p m hp
  exact hh.2.mp ((field_tests T D h).2.mp hN J a)

variable [UniversallyClosed Y.hom]
theorem reaches (hc:Covers 𝓤)(f:FieldPoint Z K) :
    ∃U∈𝓤,∃(p:DiscPoint U.R)(m:Fin U.n→ℕ),
      Schemes.specMap (puncture p) ≫ U.u=f ≫ j ∧ U.M.toSystem.Order m p := by
  obtain ⟨g,hg⟩ := extends_disc (f ≫ j)
  let y := g.left (IsLocalRing.closedPoint O)
  have hx : FieldPoint.center (Schemes.specMap incl ≫ g)∈range j.left := by rw [hg];exact ⟨f.center,rfl⟩
  have hy : y∈closure (range j.left) :=
    ((IsLocalRing.specializes_closedPoint (FieldPoint.center (Schemes.specMap incl))).map g.left.continuous).mem_closed
      isClosed_closure (subset_closure hx)
  obtain ⟨U,hu,hU⟩ := hc y hy
  obtain ⟨p,hp⟩ := into_open g U.u hU
  have he : Schemes.specMap (puncture p) ≫ U.u=Schemes.specMap incl ≫ g := by
    rw [BoundaryCrossings.puncture,Schemes.spec_comp,Category.assoc,hp]
  have ht := (U.punctured (puncture p)).mpr (he.symm ▸ hx)
  obtain ⟨m,hm⟩ := (U.M.toSystem.orders p).mp ht
  exact ⟨U,hu,p,m,he.trans hg,hm⟩

variable [Mono j.left](hc:Covers 𝓤)(hi:Lifts i)
include h hc hi
theorem detects (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K) :
    ∃U∈𝓤,∃(p:DiscPoint U.R)(m:Fin U.n→ℕ),U.M.toSystem.Order m p ∧ Reads J a U p m := by
  obtain ⟨e,he,f,hf⟩ := hi (FieldPoint.ofMap J.U a)
  let _ := he
  obtain ⟨U,hU,p,m,hp,hm⟩ := reaches 𝓤 hc f
  obtain ⟨b,C,v,hj,hv,hr⟩ := U.read h p m hm
  have hb : b=f := Over.OverMorphism.ext ((cancel_mono j.left).mp (congrArg Over.Hom.left (hj.trans hp)))
  have ht : FieldPoint.ofMap J.U ((cover e).field.comp a)=FieldPoint.ofMap C.U v := by
    rw [←hv,hb,hf,FieldPoint.ofMap,FieldPoint.ofMap,Schemes.spec_comp]
    exact Category.assoc _ _ (enter J.U)
  have H := intrinsic T D h J C _ v ht
  have B := ramify T D h J a e
  exact ⟨U,hU,p,m,hm,B.1.trans (H.1.trans hr.1),B.2.trans (H.2.trans hr.2)⟩

theorem criterion :
    (BoundaryMixed.MeromorphicTest T D ↔ Ranks 𝓤) ∧ (Weights T ↔ Cones 𝓤) := by
  refine ⟨⟨(necessary h 𝓤).1,fun g=>(field_tests T D h).1.mpr fun J a=>?_⟩,
    ⟨(necessary h 𝓤).2,fun g=>(field_tests T D h).2.mpr fun J a=>?_⟩⟩
  · obtain ⟨U,hU,p,_,_,hr⟩ := detects h 𝓤 hc hi J a
    exact hr.1.mpr (U.M.stable p (g U hU _))
  obtain ⟨U,hU,p,m,hm,hr⟩ := detects h 𝓤 hc hi J a
  exact hr.2.mpr (g U hU _ m (U.M.toSystem.contact m p hm))

end d26compact

/-!
## Global criteria for logarithmic presentations on proper schemes
-/

section d26cert

open AlgebraicBundle RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry CategoryTheory
open scoped Classical AlgebraicGeometry Schemes CurveTest CurveTest.DiscGerm
variable {X Y Z:Schemes.Space}
variable [Smooth X.hom] {P:Pair X}{l:ℕ}{d:ℤ}{k:ℕ→ℤ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (i:Z⟶X)(j:Z⟶Y)
open BoundaryCyclic (cover)
open BoundaryNearby (GoodF GoodN centers)
open RationalEtale (Pt)
variable {T D i j} (𝓤:Set (Patch T D i j))

def Result :=
  (BoundaryMixed.MeromorphicTest T D ↔ Ranks 𝓤) ∧ (Weights T ↔ Cones 𝓤) ∧
  (BoundaryMixed.Both T D ↔ Ranks 𝓤 ∧ Cones 𝓤)

variable [UniversallyClosed Y.hom][Mono j.left](hc:Covers 𝓤)(hi:Lifts i)
include h hc hi in
theorem result : Result 𝓤 := by
  obtain ⟨hf,hw⟩ := criterion h 𝓤 hc hi
  refine ⟨hf,hw,?_⟩
  rw [←hf,←hw]
  exact ⟨fun hh=>⟨fun c f v=>(hh c f v).1,fun c f v=>(hh c f v).2⟩,
    fun hh c f v=>⟨hh.1 c f v,hh.2 c f v⟩⟩

include h in
theorem compactification (q:X ⟶ Y)[IsOpenImmersion q.left](U:Set (Patch T D (𝟙 X) q))(hU:Covers U) :
    Result U := result h U hU reflexive

def Claims : Prop :=
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    (∀(J C:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ]K)(b:C.ring→ₐ[ℂ]K),
      FieldPoint.ofMap J.U a=FieldPoint.ofMap C.U b →
      (GoodF T D J a ↔ GoodF T D C b) ∧ (GoodN T D J a ↔ GoodN T D C b)) ∧
    (∀(Y Z:Schemes.Space)(i:Z⟶X)(j:Z⟶Y)(U:Set (Patch T D i j)),
      (BoundaryMixed.MeromorphicTest T D → Ranks U) ∧ (Weights T → Cones U)) ∧
    ∀(Y:Schemes.Space)[UniversallyClosed Y.hom],
      (∀(q:X⟶Y)[IsOpenImmersion q.left](U:Set (Patch T D (𝟙 X) q)),Covers U → Result U) ∧
      ∀(Z:Schemes.Space)(i:Z⟶X)(j:Z⟶Y)[Mono j.left](U:Set (Patch T D i j)),
        Covers U → Lifts i → Result U

theorem verified : Claims := fun _ _ _ _ D _ _ T h =>
  ⟨intrinsic T D h,fun _ _ _ _=>necessary h,fun _ _=>⟨compactification h,fun _ _ _ _ U=>result h U⟩⟩

end d26cert

end
end SharpPeriods.BoundaryOverlap
