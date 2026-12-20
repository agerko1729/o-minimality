module

public import PeriodApparentArcs.Theorem
public import PeriodApparentComplement.Theorem
public import PeriodBoundaryCrossings.Pullback

@[expose] public section

/-!
# Monomial coordinate curves meeting a prescribed dense open
-/

namespace SharpPeriods.BoundaryCrossings

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Realizing all integral contacts by convergent analytic germs
-/

section d25lift

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz)
open RationalEtale (Pt)
variable {R:Type} [CommRing R] [Algebra ℂ R] {n r:ℕ}

open RationalEtale (coords)

def toDisc (g:ℂ→Pt R)(h:∀a,AnalyticAt ℂ (fun z=>g z a) 0) : DiscPoint R where
  toFun a := ofAnalytic (h a)
  map_zero' := by
    change ofAnalytic (h 0)=ofAnalytic (analyticAt_const (v:=0))
    exact (DiscGerm.of_eq _ _).mpr (.of_forall fun z=>map_zero _)
  map_one' := by
    change ofAnalytic (h 1)=ofAnalytic (analyticAt_const (v:=1))
    exact (DiscGerm.of_eq _ _).mpr (.of_forall fun z=>map_one _)
  map_add' a b := by rw [←of_add,DiscGerm.of_eq]; exact .of_forall fun z=>map_add _ _ _
  map_mul' a b := by rw [←of_mul,DiscGerm.of_eq]; exact .of_forall fun z=>map_mul _ _ _
  commutes' c := by
    change ofAnalytic (h _)=ofAnalytic (analyticAt_const (v:=c))
    exact (DiscGerm.of_eq _ _).mpr (.of_forall fun z=>(g z).commutes c)
theorem toDisc_center (g:ℂ→Pt R) (h:∀a,AnalyticAt ℂ (fun z=>g z a) 0) : center (toDisc g h)=g 0 :=
  AlgHom.ext fun _=>rfl

namespace System
variable (S:System R n r) (x:Pt R) [Algebra.Smooth ℂ R]
theorem prescribe (v:Fin n→O) (h:∀i,zeroAt (v i)=x (S.u i)) :
    ∃p:DiscPoint R,center p=x ∧ ∀i,p (S.u i)=v i := by
  obtain ⟨g⟩ := ApparentArcs.local_inverse S.coordinates x
  let f := fun z i=>DiscGerm.eval (v i) z
  have hf : AnalyticAt ℂ f 0 := AnalyticAt.pi fun i=>eval_analytic _
  have hc : f 0=coords S.u x := funext fun i=>(eval_origin _).trans (h i)
  have he : ∀a,AnalyticAt ℂ (fun z=>g.g (f z) a) 0 := fun a=>
    (hc.symm ▸ g.analytic a).comp hf
  refine ⟨toDisc (g.g ∘ f) he,?_,fun i=>?_⟩
  · rw [toDisc_center,Function.comp_apply,hc,g.center]
  change ofAnalytic (he (S.u i))=v i
  rw [←of_eval (v i),DiscGerm.of_eq]
  have ht := hf.continuousAt.tendsto
  rw [hc] at ht
  exact (ht.eventually g.right).mono fun _ hj=>congrFun hj i

theorem realize (m:Fin n→ℕ) (hm:S.Contact x m) :
    ∃p:DiscPoint R,center p=x ∧ S.Order m p := by
  let v := fun i=>if 0<m i then X^(m i) else constant (x (S.u i))
  have marked (i:Fin n) (h:0<m i) : i∈S.marks := by
    by_contra hn
    have hh := (hm i).mp h
    rw [den,ite_eq_right hn,map_one] at hh
    exact one_ne_zero hh
  have he (i) : zeroAt (v i)=x (S.u i) := by
    unfold v
    split
    · rename_i hv
      have := (hm i).mp hv
      rw [den,ite_eq_left (marked i hv)] at this
      rw [map_pow,show zeroAt X=0 from rfl,zero_pow hv.ne',this]
    rfl
  obtain ⟨p,hp,hq⟩ := S.prescribe x v he
  refine ⟨p,hp,fun i=>?_⟩
  by_cases hl:0<m i
  · refine ⟨1,?_⟩
    rw [den,ite_eq_left (marked i hl),hq,Units.val_one,one_mul]
    exact ite_eq_left hl
  have hv : zeroAt (p (S.den i))≠0 := by change center p _≠0;rw [hp];exact mt (hm i).mpr hl
  obtain ⟨u,hu⟩ := (unit_iff _).mpr hv
  exact ⟨u,by rw [Nat.eq_zero_of_not_pos hl,pow_zero,mul_one,hu]⟩
end System

end d25lift

/-!
## Monomial coordinate curves meeting a prescribed dense open
-/

section d25curve

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz)
open RationalEtale (Pt)
variable {R:Type} [CommRing R] [Algebra ℂ R] {n r:ℕ}

open RationalEtale (coords)
open scoped AffineRings
def path (x y:Fin n→ℂ) (m:Fin n→ℕ) (z:ℂ) (i:Fin n) := x i + (y i-x i)*z^(max 1 (m i))
theorem initial (x y:Fin n→ℂ) (m:Fin n→ℕ) : path x y m 0=x := by
  funext i;rw [path,zero_pow (show max 1 (m i)≠0 by omega),mul_zero,add_zero]
theorem terminal (x y:Fin n→ℂ) (m:Fin n→ℕ) : path x y m 1=y := by
  funext i;rw [path,one_pow,mul_one,add_sub_cancel]
theorem analytic_path (x y:Fin n→ℂ) (m:Fin n→ℕ) (z:ℂ) : AnalyticAt ℂ (path x y m) z :=
  AnalyticAt.pi fun _=>analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow _))
theorem distance (x y:Fin n→ℂ) (m:Fin n→ℕ) {z:ℂ} (hz:‖z‖≤1) : dist (path x y m z) x≤dist y x := by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  refine le_trans ?_ ((dist_pi_le_iff dist_nonneg).mp le_rfl i)
  rw [path,dist_eq_norm,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)

namespace System
variable (S:System R n r) (x:Pt R) [Algebra.Smooth ℂ R] [IsDomain R]
include x in
omit [IsDomain R] in
theorem product_ne : S.product≠0 := by
  let m := fun i=>if x (S.den i)=0 then 1 else 0
  have hm : S.Contact x m := by intro i;unfold m;split <;> simp_all
  obtain ⟨p,_,hp⟩ := S.realize x m hm
  intro he
  exact (S.orders p).mpr ⟨m,hp⟩ (by rw [he,map_zero])

theorem avoid (m:Fin n→ℕ) (hm:S.Contact x m) {q:R} (hq:q≠0) :
    ∃p:DiscPoint R,center p=x ∧ S.Order m p ∧ p q≠0 := by
  obtain ⟨g⟩ := ApparentArcs.local_inverse S.coordinates x
  let u := coords S.u x
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (g.analytic q).eventually_analyticAt
  have hx : ∀ᶠ y in 𝓝 x,dist (coords S.u y) u<ε := by
    have ht : Continuous (coords S.u) := continuous_pi fun _=>AffineRings.continuous_eval _
    exact ht.continuousAt.tendsto.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨y,hy,hy0,hy1⟩ := (ApparentComplement.dense (q*S.product) S.coordinates
    (IsRegular.of_ne_zero (mul_ne_zero hq (S.product_ne x)))).inter_nhds_nonempty (hx.and g.left)
  rw [mem_ofPred_eq,map_mul,mul_ne_zero_iff] at hy
  let v := coords S.u y
  let w := path u v m
  have iw : w 0=u := initial _ _ _
  have tw : w 1=v := terminal _ _ _
  have aw (z) : AnalyticAt ℂ w z := analytic_path _ _ _ z
  have ht : Tendsto w (𝓝 0) (𝓝 u) := iw ▸ (aw 0).continuousAt.tendsto
  have hg (a:R) : AnalyticAt ℂ (fun z=>g.g (w z) a) 0 := by
    have h' : AnalyticAt ℂ (fun y=>g.g y a) (w 0) := by rw [iw];exact g.analytic a
    exact h'.comp (aw 0)
  let p := toDisc (g.g ∘ w) hg
  have hp : center p=x := by unfold p;rw [toDisc_center,Function.comp_apply,iw,g.center]
  refine ⟨p,hp,fun i=>?_,?_⟩
  · by_cases hi:0<m i
    · have hden := (hm i).mp hi
      have hd : i∈S.marks := by
        by_contra hn; rw [den,ite_eq_right hn,map_one] at hden;exact one_ne_zero hden
      have hvi : v i≠0 := by
        have hpr := hy.2
        rw [product,map_prod,Finset.prod_ne_zero_iff] at hpr
        have hr := hpr i (Finset.mem_univ _)
        rwa [den,ite_eq_left hd] at hr
      rw [den,ite_eq_left hd] at hden ⊢
      obtain ⟨c,hc⟩ := (unit_iff (constant (v i))).mpr hvi
      refine ⟨c,?_⟩
      rw [hc]
      let hI : AnalyticAt ℂ (fun z:ℂ=>z) 0 := analyticAt_id
      change ofAnalytic (hg (S.u i))=ofAnalytic (analyticAt_const (v:=v i))*ofAnalytic hI^(m i)
      rw [←of_pow,←of_mul,DiscGerm.of_eq]
      filter_upwards [ht.eventually g.right] with z hz
      change coords S.u (g.g (w z)) i=v i*z^m i
      rw [hz]
      change u i+(v i-u i)*z^(max 1 (m i))=_
      rw [show u i=0 from hden,zero_add,sub_zero,max_eq_right hi]
    have hc : zeroAt (p (S.den i))≠0 := by change center p _≠0;rw [hp];exact mt (hm i).mpr hi
    obtain ⟨c,hc⟩ := (unit_iff _).mpr hc
    exact ⟨c,by rw [Nat.eq_zero_of_not_pos hi,pow_zero,mul_one,hc]⟩
  intro hn
  have h0 : (fun z=>g.g (w z) q)=ᶠ[𝓝 0] fun _=>0 := (DiscGerm.of_eq (hg q) analyticAt_const).mp hn
  have hF : AnalyticOnNhd ℂ (fun z=>g.g (w z) q) (Metric.closedBall 0 1) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (he ((distance _ _ m hz).trans_lt hy0)).comp (aw z)
  have ha := hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_closedBall _ _).isPreconnected
    (by simp) h0 (show (1:ℂ)∈Metric.closedBall 0 1 by simp)
  change g.g (w 1) q=0 at ha
  rw [tw,hy1] at ha
  exact hy.1 ha
end System

end d25curve

end
end SharpPeriods.BoundaryCrossings
