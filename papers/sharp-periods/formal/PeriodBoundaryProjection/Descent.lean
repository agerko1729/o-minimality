module

public import PeriodBoundaryProjection.Limits

@[expose] public section

/-!
# Descent of Deligne graded freeness along projections
-/

namespace SharpPeriods.BoundaryProjection

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Kernels in logarithmic coordinates
-/

section d30ker

open Hodge (Vec CoverFrame upper)
open scoped Classical
variable {X:Type} [TopologicalSpace X] {V W:X→Type}
  [∀x,AddCommGroup (V x)] [∀x,Module ℂ (V x)] [∀x,AddCommGroup (W x)] [∀x,Module ℂ (W x)]
  {r s : ℕ} {M : Exponential.Mat r} {N : Exponential.Mat s}
  (A : Hodge.Germs V) (B : Hodge.Germs W)
  (U : CoverFrame V M) (Y : CoverFrame W N) (F : ∀x,V x→ₗ[ℂ]W x)

omit [TopologicalSpace X] in
theorem Same.ker {u:Vec r→ₗ[ℂ]Vec s} (h:Same U Y F u){z:ℂ}(hz:z∈upper) :
    (F _).ker.comap (U.b z).toLinearMap=u.ker := by
  have aux {x y:X} (a:x=y) (L:Vec r≃ₗ[ℂ]V x) (K:Vec s≃ₗ[ℂ]W y)
      (b:∀w,HEq (K (u w)) (F x (L w))) : (F _).ker.comap L.toLinearMap=u.ker := by
    subst y
    ext v
    change F x (L v)=0 ↔ u v=0
    rw [←eq_of_heq (b v),K.map_eq_zero_iff]
  exact aux (h.1 z hz) _ _ (h.2 z hz)

theorem Inter.stable {a:Vec r→ₗ[ℂ]Vec s}(h:Inter a M N) : BoundaryTransport.Preserves a.ker M := by
  intro x hx
  change a (x ᵥ* M)=0
  rw [h,show a x=0 from hx,zero_vecMul]

end d30ker

/-!
## Transfer of the ordinary kernel hypothesis to limiting frames
-/

section d30cond

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open Hodge (Vec CoverFrame upper)
namespace Map
variable (f:Map P Q) {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  {c:ℝ}(u:BoundaryInvariance.Frame D c)(v:BoundaryInvariance.Frame E c)
variable {e:ℕ}{he:0<e} {I:Set ℚ}(U:u.Chart he I)(Y:v.Chart he I)
  {a:MatrixOf u v} (h:f.Connects u v a)(hs:BoundaryLattice.Separate I)

include h hs Y
theorem kernel {z:ℂ}(hz:z∈BoundaryDisc.puncture (c/e)) :
    u.Actual U (fun x=>(f.field x).ker) z=a.ker := by
  obtain ⟨t,ht,hw⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  rw [u.reads U hz ht hw,h.ker _ _ _ ht,(f.intertwines u v U Y h hs).stable.fixes]

def Condition (A B:Flag P) := ∀x,f.sub A x=⊥ ∨ f.sub B x=⊥ ∨ (f.field x).ker≤A x⊔B x

theorem projected (A B:Flag P)(hk:f.Condition A B)
    (hd:HodgeFlags.Step D.image A)(hd':HodgeFlags.Step D.image B)
    (hg:HodgeFlags.Step E.image (f.sub A))(hg':HodgeFlags.Step E.image (f.sub B))
    (ht:BoundarySpaces.StableDimension (u.Actual U A) (u.Actual U B) (u.Limit U A) (u.Limit U B)) :
    BoundarySpaces.StableDimension (v.Actual Y (f.sub A)) (v.Actual Y (f.sub B))
      (v.Limit Y (f.sub A)) (v.Limit Y (f.sub B)) := by
  apply BoundaryProjection.projected a (BoundaryMixed.realizes_frame _ _ _ U hd)
    (BoundaryMixed.realizes_frame _ _ _ U hd') (BoundaryMixed.realizes_frame _ _ _ Y hg)
    (BoundaryMixed.realizes_frame _ _ _ Y hg') (f.actual u v U Y h hs A) (f.actual u v U Y h hs B) ht
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz
  obtain ⟨t,ht,hw⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  have hzero (L:Flag Q)(hl:L (v.cover.p t)=⊥) : v.Actual Y L z=⊥ := by
    rw [v.reads Y hz ht hw,hl,Submodule.comap_equiv_eq_map_symm,Submodule.map_bot,Submodule.map_bot]
  rcases hk (v.cover.p t) with h₁|h₂|h₃
  · exact .inl (hzero _ h₁)
  · exact .inr (.inl (hzero _ h₂))
  right;right
  rw [←h.1 t ht] at h₃
  change a.ker≤u.Actual U A z⊔u.Actual U B z
  rw [←f.kernel u v U Y h hs hz,u.reads U hz ht hw,u.reads U hz ht hw,u.reads U hz ht hw,
    ←Submodule.map_sup]
  simp only [Submodule.comap_equiv_eq_map_symm,←Submodule.map_sup]
  exact Submodule.map_mono (Submodule.map_mono h₃)
end Map

end d30cond

/-!
## Descent of Deligne graded freeness along projections
-/

section d30desc

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open Hodge (Vec CoverFrame upper)
namespace Map
variable (f:Map P Q) {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  {c:ℝ}(u:BoundaryInvariance.Frame D c)(v:BoundaryInvariance.Frame E c)
variable {e:ℕ}{he:0<e} {I:Set ℚ}(U:u.Chart he I)(Y:v.Chart he I)
  {a:MatrixOf u v} (h:f.Connects u v a)(hs:BoundaryLattice.Separate I)
variable {l:ℕ}{k:ℕ→ℤ}(T:MixedFlags.System P l k)(T':MixedFlags.System Q l k)
  (hd:MixedFlags.Accepted T D)(hg:MixedFlags.Accepted T' E)

structure Projects : Prop where
  F : ∀p,T'.G p=f.sub (T.G p)
  W : ∀j,T'.W j=f.sub (T.W j)
  kernel : ∀j p,f.Condition (T.G p) (T.W j)

variable (hp:f.Projects T T')
include hd hg hp

include h hs in
theorem free (hq:u.Free T U) : v.Free T' Y := by
  rw [BoundaryInvariance.Frame.Free,BoundaryMixed.rank_iff _ _ _ _ U hd] at hq
  rw [BoundaryInvariance.Frame.Free,BoundaryMixed.rank_iff _ _ _ _ Y hg]
  intro i p
  rw [hp.F,hp.W]
  exact f.projected u v U Y h hs _ _ (hp.kernel i p) (hd.filtered.step p) (BoundaryMixed.weight _ hd i)
    ((hp.F p) ▸ hg.filtered.step p) ((hp.W i) ▸ BoundaryMixed.weight _ hg i) (hq i p)

theorem covered (hh:Relates u v)(hu:u.Covered T) : v.Covered T' := by
  obtain ⟨a,h,_⟩:=f.identify u v hh
  obtain ⟨e,he,⟨U⟩,⟨Y⟩⟩:=common u v
  exact (BoundaryMixed.unipotent T' E _ _ hg Y).mpr (f.free u v U Y h BoundaryLattice.zero_separate
    T T' hd hg hp ((BoundaryMixed.unipotent T D _ _ hd U).mp hu))

open RelativeBetti.Monodromy (punctured)
theorem C1 (t:C(punctured c,Point S)) (h:BoundaryMixed.C1 T D t) : BoundaryMixed.C1 T' E t := by
  intro J B hb
  obtain ⟨C,A,ha⟩ := BoundaryMixed.chart D.image ⟨_,_,hb⟩
  have hm:BoundaryInvariance.pointOf C A=ᶠ[𝓝[≠] 0] BoundaryInvariance.pointOf J B := by
    filter_upwards [ha,hb,BoundaryDisc.near (c:=c)] with z hz he hv
    exact (hz hv).symm.trans (he hv)
  have hu := (CurveTest.small A.analytic).and (BoundaryRegular.solutions A C.t (C.matrix D.image.F))
  have hv := (CurveTest.small B.analytic).and (BoundaryRegular.solutions B J.t (J.matrix E.image.F))
  obtain ⟨b,⟨x,⟨Y⟩⟩,⟨y,⟨Z⟩⟩,e⟩ := (hu.and (hv.and (CurveTest.small hm))).exists
  exact f.covered ⟨C,⟨A,x⟩,Y⟩ ⟨J,⟨B,y⟩,Z⟩ T T' hd hg hp (fun z hz=>e z hz.1 hz.2) (h C A ha)

end Map

end d30desc

end
end SharpPeriods.BoundaryProjection
