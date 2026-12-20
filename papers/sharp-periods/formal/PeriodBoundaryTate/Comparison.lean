module

public import PeriodBoundaryTate.Quotient

@[expose] public section

/-!
# Relative monodromy on the residue fiber is the induced weight filtration
-/

namespace SharpPeriods.BoundaryTate

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Projection commutes with the actual limiting Hodge and weight steps
-/

section d31exact

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)
open AdmissibleBetti (Filtration Weights)
open TateVariation (Cuts Bounded)
variable (f:BoundaryProjection.Map P Q) {l:ℕ}{k:Fin l→ℤ}{W:Filtration P l}
  (w:Weights W k)(b:Bounded w){F:ℤ→Flag P}{a:ℕ→ℤ}(t:Cuts W F a)
variable (hi:f.Integral)(ho:f.Onto)(hk:Lowest f W)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  (h:MixedFlags.Accepted (source w b t) D)

open BoundaryProjection
variable {c:ℝ}(u:BoundaryInvariance.Frame D c)(v:BoundaryInvariance.Frame E c)
  {e:ℕ}{he:0<e} {I:Set ℚ}(U:u.Chart he I)(Y:v.Chart he I)
  {g:BoundaryProjection.Map.MatrixOf u v} (hg:f.Connects u v g)(hs:BoundaryLattice.Separate I)

theorem actual_mono {A B:Flag P} (h:A≤B)(z:ℂ) : u.Actual U A z ≤ u.Actual U B z :=
  Submodule.map_mono (Submodule.map_mono (h _))

theorem actual_bot {A B:Flag P} (h:∀x,A x⊓B x=⊥) {z:ℂ}(hz:z∈BoundaryDisc.puncture (c/e)) :
    u.Actual U A z ⊓ u.Actual U B z=⊥ := by
  obtain ⟨t,ht,hw⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  rw [u.reads U hz ht hw,u.reads U hz ht hw,
    ←Submodule.map_inf _ (vecMul_injective_iff_isUnit.mpr (BoundaryDisc.unit _ _)),
    ←Submodule.comap_inf,h,Submodule.comap_equiv_eq_map_symm,Submodule.map_bot,Submodule.map_bot]

include h hi ho hk hg hs
theorem weights (j:Fin (l+1)) :
    (u.Limit U ((source w b t).W j)).map g=v.Limit Y ((target f w b t hi ho hk).W j) :=
  f.flat_limit u v U Y hg hs (BoundaryMixed.weight _ h j)
    (BoundaryMixed.weight _ (accepted f w b t hi ho hk D E h) j) (h.parallel j)

theorem hodge (hu:u.Free (source w b t) U) (p:ℤ) :
    (u.Limit U (F p)).map g=v.Limit Y (f.sub (F p)) := by
  let T:=source w b t
  have et:=step f w b t hi ho hk D E h p
  by_cases hp:∀i:Fin l,p≤a i.val
  · have he':F p=T.W (Fin.last l):=funext fun x=>(BoundaryMixed.top _ h x hp).trans (w.last x).symm
    rw [he']
    exact weights f w b t hi ho hk h u v U Y hg hs _
  push Not at hp
  obtain ⟨i,hi'⟩:=hp
  let j:Fin l:=⟨0,i.pos⟩
  let A:=T.W j.succ
  have hj:a j.val+1≤p:=by have ab:=t.increasing.monotone (show j ≤ i from Nat.zero_le _);omega
  have hb (x) : F p x⊓A x=⊥:=by
    rw [inf_comm]
    apply bot_unique
    exact ((inf_le_inf_left _ (t.decreasing hj x)).trans (t.drops x j)).trans_eq (w.first x)
  have hc:∀ᶠ z in 𝓝[≠] 0,g.ker≤u.Actual U A z ∧ u.Actual U (F p) z⊓u.Actual U A z=⊥:=by
    filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz
    refine ⟨?_,actual_bot u U hb hz⟩
    rw [←f.kernel u v U Y hg hs hz]
    exact actual_mono u U (fun x=>hk x j) z
  have hu' := (BoundaryMixed.rank_iff T D _ _ U h).mp hu j.succ p
  have H:g.ker≤u.Limit U A:=fun _ ha=>(BoundaryMixed.realizes_frame D _ _ U
    (BoundaryMixed.weight T h j.succ)).value analyticAt_const (hc.mono fun _ h'=>h'.1 ha)
  have hb':u.Limit U (F p)⊓u.Limit U A=⊥:=by
    obtain ⟨z,hz,_,hz'⟩:=(hu'.and hc).exists
    apply Submodule.finrank_eq_zero.mp
    change finrank ℂ ↥(u.Actual U (F p) z⊓u.Actual U A z)=finrank ℂ ↥(u.Limit U (F p)⊓u.Limit U A) at hz
    rw [←hz,hz',finrank_bot]
  apply (f.exact_limit u v U Y hg hs (h.filtered.step p) et).mpr
  filter_upwards [hc] with z hz
  change finrank ℂ ↥(u.Actual U (F p) z⊓g.ker)=finrank ℂ ↥(u.Limit U (F p)⊓g.ker)
  rw [bot_unique ((inf_le_inf_left _ hz.1).trans_eq hz.2),bot_unique ((inf_le_inf_left _ H).trans_eq hb')]

end d31exact

/-!
## Relative monodromy on the residue fiber is the induced weight filtration
-/

section d31relative

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryProjection (Map)
open Hodge (Vec)
open AlgebraicBundle (Op)
open HodgeBundles
open Module (finrank)
open AdmissibleBetti (Filtration Weights)
open TateVariation (Cuts Bounded)
variable (f:BoundaryProjection.Map P Q) {l:ℕ}{k:Fin l→ℤ}{W:Filtration P l}
  (w:Weights W k)(b:Bounded w){F:ℤ→Flag P}{a:ℕ→ℤ}(t:Cuts W F a)
variable (hi:f.Integral)(ho:f.Onto)(hk:Lowest f W)
  {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  (h:MixedFlags.Accepted (source w b t) D)

open BoundaryProjection
variable {c:ℝ}(u:BoundaryInvariance.Frame D c)(v:BoundaryInvariance.Frame E c)
  {e:ℕ}{he:0<e} {I:Set ℚ}(U:u.Chart he I)(Y:v.Chart he I)
  {g:BoundaryProjection.Map.MatrixOf u v} (hg:f.Connects u v g)(hs:BoundaryLattice.Separate I)

open AdmissibleGraded (level)
theorem levels {A B:Type}[AddCommGroup A][Module ℂ A][AddCommGroup B][Module ℂ B]
    (m:A→ₗ[ℂ]B){X:Fin (l+1)→Submodule ℂ A}{Y:Fin (l+1)→Submodule ℂ B}
    (h:∀j,(X j).map m=Y j)(s:Fin l→ℤ)(n:ℤ) :
    (level X s n).map m=level Y s n := by simp only [level,Submodule.map_iSup,h]

variable {c':ℕ→ℤ}(T:MixedFlags.System P l c')(Z:u.Chart he {0})
abbrev localW := level (u.Limit Z ∘ T.W) (fun i:Fin l=>c' i.val)
abbrev rel (M:ℤ→Submodule ℂ (Vec u.r)) := BoundaryTransport.R D u.C u.A u.Y T Z M

include h in
theorem relative (M:ℤ→Submodule ℂ (Vec u.r)) :
    rel u (source w b t) Z M ↔ M=localW u (source w b t) Z := by
  let T:=source w b t
  let k':Fin l→ℤ:=TateVariation.centers a
  let i:=Complex.I
  let m:=BoundaryTransport.H D u.C u.A u.Y i
  let B:=BoundaryTransport.pull D u.C u.A u.Y
  let x:=B.p i
  let α:=RelativeBetti.Monodromy.straight i
  have ha:=RelativeBetti.Monodromy.straight_upper Hodge.i_upper
  let γ:=BoundaryTransport.loop D u.C u.A u.Y α ha
  have hb := RelativeBetti.Monodromy.controlled D.image B α ha (BoundaryTransport.uniform_bound D u.C u.A u.Y)
  have v:RationalHodge.Weights (TateVariation.data w b F a t):=
    ⟨fun x j=>w.increases x (Fin.castSucc_le_succ j),w.parallel⟩
  have hc : StrictMono k' := fun _ _ g=>mul_lt_mul_of_pos_left (t.increasing g) (by decide)
  obtain ⟨hq,_,hm⟩:=AdmissibleTate.tate v (TateVariation.rational w b F a t)
    (AdmissibleTate.diagonal (fun _=>rfl)) hc (by simp [k']) hb.conclusion
  have hu (j) : (u.Limit Z (T.W j)).map m.toLinearMap=W x j := by
    ext z
    rw [Submodule.mem_map_equiv]
    have he:=BoundaryTransport.fibers D u.C u.A u.Y T h Z Hodge.i_upper j (m.symm z)
    change m (m.symm z)∈W x j ↔ _ at he
    rw [LinearEquiv.apply_symm_apply] at he
    exact he.symm
  have ht : (fun n=>(localW u T Z n).map m.toLinearMap)=AdmissibleBetti.MC γ W k' :=
    (funext (levels m.toLinearMap hu k')).trans hm.symm
  have he:=BoundaryTransport.relative_iff D u.C u.A u.Y T h Z α ha M
  refine he.trans ⟨fun e=>funext fun n=>?_,fun e=>⟨hq,e ▸ ht⟩⟩
  exact Submodule.map_injective_of_injective m.injective (congrFun (e.2.trans ht.symm) n)

include h hi ho hk hg in
theorem monodromy (Y:v.Chart he {0})(n:ℤ) :
    (localW u (source w b t) Z n).map g=localW v (target f w b t hi ho hk) Y n :=
  levels g (weights f w b t hi ho hk h u v Z Y hg BoundaryLattice.zero_separate) _ n

end d31relative

end
end SharpPeriods.BoundaryTate
