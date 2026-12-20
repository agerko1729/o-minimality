module

public import PeriodBoundaryIndex.Levels

@[expose] public section

/-!
# The two disc criteria with different weight lists
-/

namespace SharpPeriods.BoundaryIndex

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Intrinsic weight filtrations of accepted mixed systems
-/

section d64weights

open AlgebraicGeometry GeometricPeriods
open RelativeBetti.DiscMonodromy (Meromorphic)
open RelativeBetti.Monodromy (punctured)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{d:ℤ}{D:PerversePeriods.Realization P d}
  {l m:ℕ}{a b:ℕ→ℤ}
variable (T:System P l a)(U:System P m b)
abbrev centers (T:System P l a):Fin l→ℤ:=BoundaryNearby.centers T
def Wt (n:ℤ):HodgeWeights.Flag P:=fun x=>level (weights T x) (centers T) n
def Same:=Wt T=Wt U ∧ T.G=U.G
theorem strict:StrictMono (centers T):=by
  intro i j h
  have a':i.val+1<l:=lt_of_le_of_lt h j.isLt
  exact (T.increasing i a').trans_le (BoundaryMixed.centers_mono T (show (⟨i.val+1,a'⟩:Fin l)≤j from h))

variable {T U}(t:Accepted T D)(u:Accepted U D)(s:Same T U)
include t
theorem indexed (x:Point S):Indexed (weights T x) (centers T):=
  ⟨T.graded.first _,(BoundaryMixed.admissibleWeights _ t).increases _,strict _⟩
theorem atCenter (i:Fin l):Wt T (centers T i)=T.W i.succ:=
  funext fun x=>next (indexed t x).up (strict _) i
theorem select (k:ℤ):∃i:Fin (l+1),Wt T k=T.W i:=by
  obtain ⟨i,hi⟩:=common (R:=ℂ) k (centers T)
  exact ⟨i,funext fun x=>hi _ _ (indexed t x).up (T.graded.first _)⟩
include u s
theorem exchange (i:Fin (l+1)):∃j:Fin (m+1),T.W i=U.W j:=by
  cases i using Fin.cases with
  | zero=>exact ⟨0,funext fun x=>(T.graded.first x).trans (U.graded.first x).symm⟩
  | succ i=>
    obtain ⟨j,hj⟩:=select u (centers T i)
    exact ⟨j,(atCenter t i).symm.trans ((congrFun s.1 _).trans hj)⟩

end d64weights

/-!
## Both disc tests depend only on the two actual integer filtrations
-/

section d64disc

open scoped Schemes
open AlgebraicGeometry GeometricPeriods
open RelativeBetti.DiscMonodromy (Meromorphic)
open RelativeBetti.Monodromy (punctured)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{d:ℤ}{D:PerversePeriods.Realization P d}
  {l m:ℕ}{a b:ℕ→ℤ}
variable (T:System P l a)(U:System P m b)

variable {T U}(t:Accepted T D)(u:Accepted U D)(s:Same T U)
open BoundaryInvariance (Frame)
include t u s
theorem hodge {r:ℝ}(x:Frame D r){e:ℕ}{he:0<e}{I:Set ℚ}(q:x.Chart he I):
    x.Free U q→x.Free T q:=by
  rw [Frame.Free,Frame.Free,BoundaryMixed.rank_iff _ _ _ _ _ u,BoundaryMixed.rank_iff _ _ _ _ _ t]
  intro h i p
  obtain ⟨j,e'⟩:=exchange t u s i
  rw [s.2,e']
  exact h j p

theorem stalk (x:Point S)(N:Module.End ℂ (MixedComparison.V P x))(H:ℤ→Submodule ℂ (MixedComparison.V P x)):
    RelativeMonodromy.Relative N (weights T x) (centers T) H ↔
      RelativeMonodromy.Relative N (weights U x) (centers U) H:=
  relative (indexed t x) (indexed u x) (funext fun k=>congrFun (congrFun s.1 k) x) H

theorem tests {r:ℝ}(g:C(punctured r,Point S))(h:Meromorphic g):
    (BoundaryMixed.C1 T D g ↔ BoundaryMixed.C1 U D g) ∧
    (BoundaryMixed.C2 T g ↔ BoundaryMixed.C2 U g):=by
  obtain ⟨_,v,hv,⟨q⟩⟩:=(BoundaryInvariance.exists_chart (D:=D) g h).exists
  constructor
  · rw [BoundaryInvariance.local_test T t t _ _ g hv,BoundaryInvariance.local_test U u u _ _ g hv,
        BoundaryMixed.unipotent T D _ _ t q,BoundaryMixed.unipotent U D _ _ u q]
    exact ⟨hodge u t ⟨s.1.symm,s.2.symm⟩ _ _,hodge t u s _ _⟩
  refine forall_congr' fun x=>forall_congr' fun γ=>?_
  have a':=AdmissibleBetti.disc g (BoundaryMixed.admissibleWeights _ t) h γ
  have b':=AdmissibleBetti.disc g (BoundaryMixed.admissibleWeights _ u) h γ
  exact a'.complex_iff.trans ((exists_congr (stalk t u s (g x) _)).trans b'.complex_iff.symm)

theorem both:Both T D ↔ Both U D:=
  forall_congr' fun _=>forall_congr' fun g=>imp_congr_right fun h=>
    and_congr (tests t u s g h).1 (tests t u s g h).2

end d64disc

/-!
## The two disc criteria with different weight lists
-/

section d64cert

open AlgebraicGeometry GeometricPeriods
open RelativeBetti.DiscMonodromy (Meromorphic)
open RelativeBetti.Monodromy (punctured)
open MixedFlags (System Accepted)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{d:ℤ}{D:PerversePeriods.Realization P d}
  {l m:ℕ}{a b:ℕ→ℤ}
variable (T:System P l a)(U:System P m b)

open scoped Schemes
structure Claims:Prop where
  relative:∀{R V:Type}[CommRing R][AddCommGroup V][Module R V]{l n:ℕ}
    {N:Module.End R V}{W:Fin (l+1)→Submodule R V}{c:Fin l→ℤ}
    {U:Fin (n+1)→Submodule R V}{d:Fin n→ℤ},Indexed W c→Indexed U d→level W c=level U d→
    ∀H,RelativeMonodromy.Relative N W c H ↔ RelativeMonodromy.Relative N U d H
  systems:∀{S:Schemes.Space}[Smooth S.hom]{P:Pair S}{d:ℤ}{D:PerversePeriods.Realization P d}
    {l m:ℕ}{a b:ℕ→ℤ}{T:System P l a}{U:System P m b},Accepted T D→Accepted U D→Same T U→
      (Both T D ↔ Both U D) ∧ ∀(r:ℝ)(g:C(punctured r,Point S)),Meromorphic g→
        (BoundaryMixed.C1 T D g ↔ BoundaryMixed.C1 U D g) ∧ (BoundaryMixed.C2 T g ↔ BoundaryMixed.C2 U g)

theorem verified:Claims:=⟨@relative,fun t u s=>⟨both t u s,fun _=>tests t u s⟩⟩

end d64cert

end
end SharpPeriods.BoundaryIndex
