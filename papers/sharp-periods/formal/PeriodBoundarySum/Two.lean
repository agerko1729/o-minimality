module

public import PeriodBoundarySum.Weights

@[expose] public section

/-!
# Algebraic acceptance and an unconditional second test
-/

namespace SharpPeriods.BoundarySum

open Set Function Filter Topology Matrix AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Relations supported on the lowest weights
-/

section d49low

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

variable [Fintype ι](X Y:∀i,Flag (A i))

def Lower:=∀x (u:∀i,V (A i) x),(∑i,(f i).field x (u i))=0 → ∀i,u i∈X i x

theorem expand {x:Point S}{z:V Q x}(h:z∈join f X x):
    ∃u:∀i,V (A i) x,(∀i,u i∈X i x) ∧ (∑i,(f i).field x (u i))=z:=by
  obtain ⟨v,hv,e⟩:=(Submodule.mem_iSup_iff_exists_finsupp _ _).mp h
  choose a ha b using hv
  refine ⟨a,ha,?_⟩
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl)] at e
  exact (Finset.sum_congr rfl (fun i _=>b i)).trans e

theorem complementary (h:∀i x,IsCompl (X i x) (Y i x))(ho:Onto f)(hl:Lower f X)(x:Point S):
    IsCompl (join f X x) (join f Y x):=by
  refine ⟨Submodule.disjoint_def.mpr (fun z hz ha=>?_ ),codisjoint_iff.mpr ?_⟩
  · obtain ⟨a,h₁,e₁⟩:=expand f X hz
    obtain ⟨b,h₂,e₂⟩:=expand f Y ha
    have hb:=hl x (b-a) (by simp only [Pi.sub_apply,map_sub,Finset.sum_sub_distrib,e₂,e₁,sub_self])
    have hb' (i):b i=0:=Submodule.disjoint_def.mp (h i x).disjoint _
      ((sub_add_cancel (b i) (a i)) ▸ (X i x).add_mem (hb i) (h₁ i)) (h₂ i)
    simp only [←e₂,hb',map_zero,Finset.sum_const_zero]
  have h' : X⊔Y=(fun _=>⊤):=funext fun i=>funext fun t=>(h i t).sup_eq_top
  exact congrFun ((sup f X Y).symm.trans ((congrArg (join f) h').trans ho)) x

end d49low

/-!
## Two Tate grades with a complementary Hodge step
-/

section d49single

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

open MarkedVariation (a)
open MarkedWeights (centers)

abbrev filtration (L:Flag P): Filtration P 2:=fun x=>![⊥,L x,⊤]
abbrev hod (J:Flag P)(p:ℤ):Flag P:=fun x=>if p≤0 then ⊤ else if p=1 then J x else ⊥

theorem cuts (L J:Flag P)(h:∀x,IsCompl (L x) (J x)):TateVariation.Cuts (filtration L) (hod J) a:=by
  refine ⟨fun _ _ e=>Int.ofNat_lt.mpr e,?_,?_,?_⟩
  · intro j k e x
    unfold hod
    split_ifs <;> first | exact le_top | exact bot_le | exact le_rfl | omega
  · intro x i
    fin_cases i
    · change ⊥⊔(L x⊓⊤)=L x
      simp
    change L x⊔(⊤⊓J x)=⊤
    rw [top_inf_eq,(h x).sup_eq_top]
  intro x i
  fin_cases i
  · exact (h x).disjoint.le_bot
  exact inf_le_right.trans bot_le

theorem narrow (J:Flag P):LogarithmicFlags.Narrow (hod J):=by
  intro p
  by_cases h:p≤0
  · exact Or.inl (fun _=>ite_eq_left h)
  right
  intro x
  rw [hod,ite_eq_right (by omega),ite_eq_right (by omega)]

structure Data (P:Pair S) where
  low:Flag P
  high:Flag P
  w:Weights (filtration low) centers
  b:Bounded w
  pair:∀x,IsCompl (low x) (high x)

namespace Data
variable (t:Data P)
def system : MixedFlags.System P 2 (TateVariation.weight a):=
  TateVariation.system t.w t.b (hod t.high) a (cuts t.low t.high t.pair)

variable {d:ℤ}(D:PerversePeriods.Realization P d)
theorem step (j:Fin 3):HodgeFlags.Step D.image (fun x=>filtration t.low x j):=by
  obtain ⟨Y,hy,_⟩:=(HodgeWeights.correspondence D _ (fun x=>t.w.defined x j)).mp (t.w.parallel j)
  exact (HodgeFlags.criterion D.image _).mpr ⟨Y,hy⟩

theorem ranks (x:Point S):
    MixedFlags.rank t.low x + MixedFlags.rank t.high x=MixedFlags.rank (⊤:Flag P) x:=by
  change Module.finrank ℂ (t.low x)+Module.finrank ℂ (t.high x)=Module.finrank ℂ (⊤:Submodule ℂ (V P x))
  have:=MixedFlags.finite P x
  rw [finrank_top]
  exact Submodule.finrank_add_eq_of_isCompl (t.pair x)
include D in
theorem constant:MixedFlags.Constant t.high:=by
  intro x
  filter_upwards [MixedFlags.locally_constant _ _ (t.step D 1) x,
    MixedFlags.locally_constant _ _ (t.step D 2) x] with y e g
  change MixedFlags.rank t.low y=MixedFlags.rank t.low x at e
  change MixedFlags.rank (⊤:Flag P) y=MixedFlags.rank (⊤:Flag P) x at g
  have:=t.ranks x
  have:=t.ranks y
  omega
end Data

end d49single

/-!
## Algebraic acceptance and an unconditional second test
-/

section d49acc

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

open MarkedVariation (a)
open MarkedWeights (centers)

namespace Data
variable (t:Data P){d:ℤ}(D:PerversePeriods.Realization P d)

theorem accepted (h:MixedFlags.Generated D.image t.high):MixedFlags.Accepted t.system D:=by
  apply (TateVariation.accepted _ _ _ _ _ _).mpr
  refine ⟨fun p=>(cuts _ _ t.pair).decreasing (by omega),fun p=>?_,
    LogarithmicFlags.transverse D.image _ (narrow _)⟩
  by_cases g:p≤0
  · rw [show hod t.high p=⊤ from funext fun _=>ite_eq_left g]
    exact t.step D 2
  by_cases e:p=1
  · rw [e]
    exact MixedFlags.algebraic D.image t.high h (t.constant D)
  rw [show hod t.high p=⊥ from funext fun _=>(ite_eq_right g).trans (ite_eq_right e)]
  exact t.step D 0

theorem tests (h:BoundaryMixed.MeromorphicTest t.system D):BoundaryMixed.Both t.system D:=
  fun _ g hg=>⟨h _ g hg,TateVariation.all t.w t.b _ _ (cuts _ _ t.pair) g hg⟩
end Data

end d49acc

end
end SharpPeriods.BoundarySum
