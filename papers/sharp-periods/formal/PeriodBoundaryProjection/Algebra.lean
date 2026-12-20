module

public import PeriodBoundaryMaps.Theorem
public import PeriodDeligneRationalCurves
public import PeriodRationalMorphism.Theorem
public import PeriodTateVariation.Theorem

@[expose] public section

/-!
# Finite monodromy passes to the projected weight grades
-/

namespace SharpPeriods.BoundaryProjection

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Transport and the algebraic realization of a map on relative cycles
-/

section d30map

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

/-- A map on the relative cycles of specified stable pairs. The cohomology arrow goes from P to Q. -/
structure Map (P Q:Pair S) where
  cycle : ∀x,Q.cycles x→ₗ[ℂ]P.cycles x
  along : ∀{x y}(γ:Path x y){a b},Q.Travels γ a b → P.Travels γ (cycle x a) (cycle y b)

namespace Map
variable (f:Map P Q)
def field (x:Point S) : V P x →ₗ[ℂ] V Q x := (f.cycle x).dualMap
def Integral := ∀x,MapsTo (f.field x) (P.lattice.carrier x) (Q.lattice.carrier x)
def Onto := ∀x,Surjective (f.field x)
abbrev sub (H:Flag P) : Flag Q := fun x=>(H x).map (f.field x)

theorem homology {x y:Point S} (γ:Path x y) (v:Q.cycles x) :
    f.cycle y (cycles Q γ v)=cycles P γ (f.cycle x v) := by
  let D:=GeometricGlobal.image P 0
  apply (D.dual y).injective
  exact (D.travel γ (f.along γ (RationalHodge.enters Q.space Q.degree Q.stable γ 1 γ.target v).symm)).trans
    (RelativeBetti.Monodromy.agrees D γ _).symm

theorem move {x y:Point S} (γ:Path x y) (a:V P x) :
    f.field y (forms P γ a)=forms Q γ (f.field x a) := by
  apply LinearMap.ext
  intro b
  obtain ⟨u,rfl⟩ := (cycles Q γ).surjective b
  change a ((cycles P γ).symm (f.cycle y (cycles Q γ u)))=a (f.cycle x ((cycles Q γ).symm (cycles Q γ u)))
  erw [f.homology γ u,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem germs {x:Point S}(a:∀y,V P y)(h:a∈P.germs x) : (fun y=>f.field y (a y))∈Q.germs x := by
  obtain ⟨O,hO,he⟩:=h
  exact ⟨O,hO,fun γ hγ v w hv=>he γ hγ _ _ (f.along γ hv)⟩

variable (D:Image P)(E:Image Q)
def dual : RationalTransport.Family E.M D.M := fun x=>
  (D.dual x).toLinearMap.comp ((f.cycle x).comp (E.dual x).symm.toLinearMap)
theorem dual_apply (x:Point S)(v:Q.cycles x) : f.dual D E x (E.dual x v)=D.dual x (f.cycle x v) := by
  change D.dual x (f.cycle x ((E.dual x).symm (E.dual x v)))=_
  rw [LinearEquiv.symm_apply_apply]

theorem preserves : RationalTransport.Preserves E.F D.F (f.dual D E) := by
  apply RationalTransport.Intertwines.preserves
  intro x y γ a
  induction γ using Quotient.inductionOn with
  | h γ =>
    obtain ⟨v,rfl⟩ := (E.dual x).surjective a
    change f.dual D E y (AlgebraicBundle.parallel E.F (.mk γ) (E.dual x v)) =
      AlgebraicBundle.parallel D.F (.mk γ) (f.dual D E x (E.dual x v))
    rw [f.dual_apply,←RelativeBetti.Monodromy.agrees,←RelativeBetti.Monodromy.agrees]
    exact (f.dual_apply D E y (cycles Q γ v)).trans (congrArg (D.dual y) (f.homology γ v))

def Reads (m:D.M⟶E.M) := ∀(U:S.left.Opens)(x:Point S)(hx:Schemes.origin x∈U)(v:Γ(D.M,U)),
    MixedFlags.read E x hx (m.app U v)=f.field x (MixedFlags.read D x hx v)

theorem reads {m:D.M⟶E.M}(h:RationalMorphism.Realizes (f.dual D E) m) : f.Reads D E m := by
  intro U x hx v
  rw [MixedFlags.value,MixedFlags.value]
  apply LinearMap.ext
  intro a
  change E.period _ x a=D.period v x (f.cycle x a)
  have hh:=h U v x hx (E.dual x a)
  have he:=f.dual_apply D E x a
  rw [he] at hh
  exact (E.eval _ x a).symm.trans (hh.trans (D.eval v x _))

end Map

end d30map

/-!
## The images of subbundles under horizontal projections of specified constant rank
-/

section d30algebra

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

namespace Map
variable (f:Map P Q){a b:ℤ}(D:PerversePeriods.Realization P a)(E:PerversePeriods.Realization Q b)

theorem algebraic :
    ∃!m:D.image.M⟶E.image.M,f.Reads D.image E.image m ∧ RationalMorphism.Flat E.image.F D.image.F m := by
  have hp:=f.preserves D.image E.image
  obtain ⟨m,hm,hh⟩ := RationalMorphism.realize (RationalMorphism.on_scheme _ hp
    (WeylKatz.Bundle.Global.frames _ E.arithmetic) (WeylKatz.Bundle.Global.frames _ D.arithmetic))
  refine ⟨m,⟨f.reads D.image E.image hm,hm.flat hp⟩,fun u hu=>hh u fun U v x hx w=>?_⟩
  obtain ⟨z,rfl⟩ := (E.image.dual x).surjective w
  rw [f.dual_apply,D.image.eval,E.image.eval]
  have ht:=hu.1 U x hx v
  rw [MixedFlags.value,MixedFlags.value] at ht
  exact LinearMap.congr_fun ht z

theorem generated {W:Flag P}(hw:MixedFlags.Generated D.image W) : MixedFlags.Generated E.image (f.sub W) := by
  obtain ⟨m,⟨hm,_⟩,_⟩ := f.algebraic D E
  rintro x U hx w ⟨v,hv,rfl⟩
  obtain ⟨t,ht,rfl⟩ := hw x U hx v hv
  refine ⟨_,(MixedFlags.mem E.image _).mpr fun y hy=>?_,hm U.val x hx t⟩
  exact ⟨_,(MixedFlags.mem D.image _).mp ht _ hy,(hm U.val y hy t).symm⟩

theorem step {W:Flag P}(hw:HodgeFlags.Step D.image W)(hc:MixedFlags.Constant (f.sub W)) :
    HodgeFlags.Step E.image (f.sub W) :=
  MixedFlags.algebraic _ _ (f.generated D E (MixedFlags.generated _ _ hw)) hc

theorem independent {W:Flag P}(hw:HodgeFlags.Step D.image W)
    (hi:∀x,Disjoint (f.field x).ker (W x)) : HodgeFlags.Step E.image (f.sub W) := by
  have he (x) : MixedFlags.rank (f.sub W) x=MixedFlags.rank W x := by
    let t:=(f.field x).domRestrict (W x)
    have hv : Injective t := by
      apply LinearMap.ker_eq_bot.mp
      refine bot_unique fun u hu=>?_
      exact Subtype.ext (Submodule.disjoint_def.mp (hi x) _ hu u.property)
    change Module.finrank ℂ ((W x).map (f.field x))=Module.finrank ℂ (W x)
    rw [←LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj hv
  refine f.step D E hw fun x=>?_
  filter_upwards [MixedFlags.locally_constant D.image W hw x] with y hy
  exact (he y).trans (hy.trans (he x).symm)
end Map

end d30algebra

/-!
## Parallel rational weight steps on quotients
-/

section d30weights

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open AdmissibleBetti (Filtration Weights TC)
namespace Map
variable (f:Map P Q){l:ℕ}{k:Fin l→ℤ}{W:Filtration P l} (w:Weights W k)
  (h:f.Integral)(ho:f.Onto)

abbrev weight (W:Filtration P l) : Filtration Q l := fun x j=>(W x j).map (f.field x)
include w in
theorem commute {x y:Point S}(γ:Path x y)(j:Fin (l+1)) :
    (f.weight W x j).map (forms Q γ).toLinearMap=f.weight W y j := by
  have he : (forms Q γ).toLinearMap.comp (f.field x)=(f.field y).comp (forms P γ).toLinearMap :=
    LinearMap.ext fun a=>(f.move γ a).symm
  have hi : (W x j).map (forms P γ).toLinearMap=W y j := by
    ext v
    rw [Submodule.mem_map_equiv,←w.transport γ j,LinearEquiv.apply_symm_apply]
  rw [weight,←Submodule.map_comp,he,Submodule.map_comp,hi]

include w in
theorem parallel (j:Fin (l+1)) : Hodge.Parallel Q.germs (fun x v=>v∈f.weight W x j) := by
  refine BettiModel.parallel _ _ Q.stable (RelativeBetti.contracts_scheme S).joins _ ?_
  intro x y γ v
  change forms Q γ v∈f.weight W y j ↔ v∈f.weight W x j
  rw [←f.commute w γ j,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

include h w ho in
theorem weights : Weights (f.weight W) k where
  first x := by rw [weight,w.first,Submodule.map_bot]
  last x := by rw [weight,w.last,Submodule.map_top,LinearMap.range_eq_top.mpr (ho x)]
  increases x _ _ hv := Submodule.map_mono (w.increases x hv)
  centers := w.centers
  parallel := f.parallel w
  defined x j := DeligneRationalCurves.rational (f.field x) (by
    rintro z ⟨n,hn,hz⟩
    refine ⟨n,hn,?_⟩
    simpa only [map_smul,map_nsmul] using h x hz) (w.defined x j)

theorem trivial {x:Point S}(γ:Path x x)(ht:AdmissibleGraded.Trivial (TC P γ-1) (W x)) :
    AdmissibleGraded.Trivial (TC Q γ-1) (f.weight W x) := by
  rintro i _ ⟨v,hv,rfl⟩
  refine ⟨_,ht i hv,?_⟩
  change f.field x (forms P γ v-v)=forms Q γ (f.field x v)-f.field x v
  rw [map_sub,f.move]
end Map

end d30weights

/-!
## Finite monodromy passes to the projected weight grades
-/

section d30finite

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open AdmissibleBetti (Filtration Weights TC)
namespace Map
variable (f:Map P Q){l:ℕ}{k:Fin l→ℤ}{W:Filtration P l} (w:Weights W k)
  (h:f.Integral)(ho:f.Onto)

open TateVariation (Bounded low act high)
variable (v:Weights (f.weight W) k)
theorem determine (i:Fin l){x y:Point S}(γ δ:Path x y) (he:act w i γ=act w i δ) : act v i γ=act v i δ := by
  refine LinearEquiv.ext fun z=>?_
  obtain ⟨b,rfl⟩ := (low (f.weight W) i x).mkQ_surjective z
  obtain ⟨a,ha,hb⟩ := b.property
  let t:high W i x:=⟨a,ha⟩
  have h:=DFunLike.congr_fun he ((low W i x).mkQ t)
  rw [TateVariation.action,TateVariation.action] at h ⊢
  have ht : forms P γ a-forms P δ a∈W y i.castSucc := (Submodule.Quotient.eq (low W i y)).mp h
  apply (Submodule.Quotient.eq _).mpr
  change forms Q γ b.val-forms Q δ b.val ∈ (W y i.castSucc).map (f.field y)
  exact ⟨_,ht,by rw [map_sub,f.move,f.move,hb]⟩

theorem bounded (hb:Bounded w) : Bounded v := by
  intro i x
  let _ : Finite (TateVariation.orbit w i x x) := (hb i x).to_subtype
  let t := fun a:TateVariation.orbit w i x x=>act v i a.property.choose
  refine (finite_range t).subset ?_
  rintro _ ⟨γ,rfl⟩
  let a:TateVariation.orbit w i x x:=⟨act w i γ,mem_range_self γ⟩
  exact ⟨a,f.determine w v i _ γ a.property.choose_spec⟩
end Map

end d30finite

end
end SharpPeriods.BoundaryProjection
