module

public import PeriodBoundarySpan.Theorem
public import PeriodBoundaryTate.Theorem

@[expose] public section

/-!
# Finite monodromy on the weight grades of a joint image
-/

namespace SharpPeriods.BoundarySum

open Set Function Filter Topology Matrix AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Generation and rationality of a sum of flags
-/

section d49gen

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open AdmissibleBetti (Filtration Weights)
open TateVariation (Bounded)
variable {ι:Type}{A:ι→Pair S}(f:∀i,Map (A i) Q)

abbrev join (X:∀i,Flag (A i)):Flag Q:=fun x=>⨆i,(f i).sub (X i) x
def Onto:=join f (fun _=>⊤)=⊤
theorem sup (X Y:∀i,Flag (A i)):join f (X⊔Y)=join f X⊔join f Y:=by
  funext x
  simp only [join,BoundaryProjection.Map.sub,Pi.sup_apply,Submodule.map_sup,iSup_sup_eq]
theorem bot:join f (fun _=>⊥)=⊥:=by
  funext x
  simp only [join,BoundaryProjection.Map.sub,Pi.bot_apply,Submodule.map_bot,iSup_bot]

theorem generated {d:ι→ℤ}{s:ℤ}(D:∀i,PerversePeriods.Realization (A i) (d i))
    (E:PerversePeriods.Realization Q s)(X:∀i,Flag (A i))
    (h:∀i,HodgeFlags.Step (D i).image (X i)):MixedFlags.Generated E.image (join f X):=by
  intro x U hx z hz
  refine Submodule.iSup_induction (motive:=fun v=>∃a∈MixedFlags.sections E.image (join f X) U.val,
    MixedFlags.read E.image x hx a=v) _ hz (fun i v hv=>?_) ⟨0,Submodule.zero_mem _,map_zero _⟩ ?_
  · obtain ⟨a,ha,he⟩:=(f i).generated (D i) E (MixedFlags.generated _ _ (h i)) x U hx v hv
    exact ⟨a,(MixedFlags.mem _ _).mpr fun y hy=>Submodule.mem_iSup_of_mem i
      ((MixedFlags.mem _ _).mp ha y hy),he⟩
  rintro a b ⟨u,hu,rfl⟩ ⟨t,ht,rfl⟩
  exact ⟨_,Submodule.add_mem _ hu ht,map_add _ _ _⟩

theorem rational {B:Type}[AddCommGroup B][Module ℂ B](L:Set B)(U:ι→Submodule ℂ B)
    (h:∀i,RationalHodge.Rational L (U i)):RationalHodge.Rational L (⨆i,U i):=by
  let R:=fun i=>(U i).subtype '' RationalHodge.within L (U i)
  have eqn (i):Submodule.span ℂ (R i)=U i:=by
    change Submodule.span ℂ ((U i).subtype '' _)=_
    rw [←Submodule.map_span,h i,Submodule.map_top,Submodule.range_subtype]
  have he:Submodule.span ℂ (⋃i,R i)=⨆i,U i:=by rw [Submodule.span_iUnion];simp_rw [eqn]
  rw [←he]
  exact DeligneTate.generated (iUnion_subset fun _ _ ⟨_,h',e⟩=>e ▸ h')

end d49gen

/-!
## The joint image of rational parallel weights
-/

section d49wt

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open AdmissibleBetti (Filtration Weights)
open TateVariation (Bounded)
variable {ι:Type}{A:ι→Pair S}(f:∀i,Map (A i) Q)

variable {l:ℕ}{k:Fin l→ℤ}{W:∀i,Filtration (A i) l}(w:∀i,Weights (W i) k)

abbrev weight (W:∀i,Filtration (A i) l):Filtration Q l:=fun x j=>⨆i,(f i).weight (W i) x j

include w
theorem parallel (j:Fin (l+1)):Hodge.Parallel Q.germs (fun x v=>v∈weight f W x j):=by
  refine BettiModel.parallel _ _ Q.stable (RelativeBetti.contracts_scheme S).joins _ ?_
  intro x y γ v
  have h:(weight f W x j).map (forms Q γ).toLinearMap=weight f W y j:=by
    rw [weight,Submodule.map_iSup]
    exact iSup_congr fun i=>(f i).commute (w i) γ j
  change forms Q γ v∈weight f W y j ↔ v∈weight f W x j
  rw [←h,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]

theorem weights (hk:Monotone k)(he:∀i,(f i).Integral)(ho:Onto f):Weights (weight f W) k where
  first x:=by
    simp only [weight,BoundaryProjection.Map.weight,(w _).first,Submodule.map_bot,iSup_bot]
  last x:=by
    have h:=congrFun ho x
    simpa only [weight,BoundaryProjection.Map.weight,(w _).last,join,BoundaryProjection.Map.sub,Pi.top_apply] using h
  increases x _ _ h:=iSup_mono fun i=>Submodule.map_mono ((w i).increases x h)
  centers:=hk
  parallel:=parallel f w
  defined x j:=rational _ _ (fun i=>DeligneRationalCurves.rational ((f i).field x) (by
    rintro z ⟨n,hn,hz⟩
    refine ⟨n,hn,?_⟩
    simpa only [map_smul,map_nsmul] using he i x hz) ((w i).defined x j))

end d49wt

/-!
## Finite monodromy on the weight grades of a joint image
-/

section d49bdd

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open AdmissibleBetti (Filtration Weights)
open TateVariation (Bounded)
variable {ι:Type}{A:ι→Pair S}(f:∀i,Map (A i) Q)

variable {l:ℕ}{k:Fin l→ℤ}{W:∀i,Filtration (A i) l}(w:∀i,Weights (W i) k)

open TateVariation (low high act orbit)
variable (v:Weights (weight f W) k)

theorem determine (j:Fin l){x y:Point S}(γ δ:Path x y)
    (he:∀i,act (w i) j γ=act (w i) j δ):act v j γ=act v j δ:=by
  refine LinearEquiv.ext fun z=>?_
  obtain ⟨b,rfl⟩:=(low (weight f W) j x).mkQ_surjective z
  rw [TateVariation.action,TateVariation.action]
  apply (Submodule.Quotient.eq _).mpr
  let m:=(forms Q γ).toLinearMap-(forms Q δ).toLinearMap
  suffices weight f W x j.succ ≤ (weight f W y j.castSucc).comap m from this b.prop
  refine iSup_le fun i=>?_
  rintro _ ⟨u,hu,rfl⟩
  have h:=DFunLike.congr_fun (he i) ((low (W i) j x).mkQ ⟨u,hu⟩)
  rw [TateVariation.action,TateVariation.action] at h
  have hx:forms (A i) γ u-forms (A i) δ u∈W i y j.castSucc:=(Submodule.Quotient.eq (low (W i) j y)).mp h
  apply Submodule.mem_iSup_of_mem i
  refine ⟨_,hx,?_⟩
  rw [map_sub,(f i).move,(f i).move]
  rfl

theorem bounded [Finite ι](hb:∀i,Bounded (w i)):Bounded v:=by
  intro j x
  let _ (i):Finite (orbit (w i) j x x):=(hb i j x).to_subtype
  let q:Path x x→∀i,orbit (w i) j x x:=fun γ i=>⟨_,mem_range_self γ⟩
  let F:range q→_:=fun z=>act v j z.prop.choose
  refine (finite_range F).subset ?_
  rintro _ ⟨γ,rfl⟩
  let y:range q:=⟨q γ,mem_range_self γ⟩
  exact ⟨y,determine f w v j _ _ (fun i=>congrArg Subtype.val (congrFun y.prop.choose_spec i))⟩

end d49bdd

end
end SharpPeriods.BoundarySum
