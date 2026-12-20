module

public import PeriodBoundaryProjection.Theorem

@[expose] public section

/-!
# A specialization map carrying the span of a source pair of steps
-/

namespace SharpPeriods.BoundarySpan

open Set Function Filter Topology Matrix AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Sum of the specialized Hodge and weight steps
-/

section d48sum

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryInvariance (Frame)
open BoundarySpaces (Realizes)
open BoundaryLattice (place)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  {c:ℝ}(u:Frame D c)(v:Frame E c)
  {e:ℕ}{he:0<e}(U:u.Chart he {0})(Y:v.Chart he {0})

variable {A B:Flag P} (a:HodgeFlags.Step D.image A)(b:HodgeFlags.Step D.image B)
abbrev formal (A:Flag P):=BoundaryMixed.formal D u.C u.A.toGerm U A

theorem actual_mono (h:A≤B)(z:ℂ):u.Actual U A z≤u.Actual U B z:=
  Submodule.map_mono (Submodule.map_mono (h _))

theorem full {z:ℂ}(hz:z∈BoundaryDisc.puncture (c/e)):u.Actual U ⊤ z=⊤:=by
  let r:=BoundaryMixed.read D.image u.C (u.A.point (z^e))
  let w:=BoundaryDisc.frame (BoundaryDisc.ramify u.Y he) U.B z
  change Submodule.map w.vecMulLinear (Submodule.map r.toLinearMap ⊤)=⊤
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr r.surjective,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (Matrix.vecMul_surjective_iff_isUnit.mpr (BoundaryDisc.invertible _ _ hz))

theorem splits (z:ℂ):u.Actual U (A⊔B) z=u.Actual U A z⊔u.Actual U B z:=by
  simp only [BoundaryInvariance.Frame.Actual,BoundaryMixed.actual,BoundaryMixed.atFiber,
    Pi.sup_apply,Submodule.map_sup]

theorem joint {ι:Type}(F:ι→Flag P)(z:ℂ):u.Actual U (⨆i,F i) z=⨆i,u.Actual U (F i) z:=by
  simp only [BoundaryInvariance.Frame.Actual,BoundaryMixed.actual,BoundaryMixed.atFiber,
    iSup_apply,Submodule.map_iSup]

include a b
theorem order (h:A≤B):formal u U A≤formal u U B:=
  ((BoundaryMixed.realizes_frame D _ _ U a).le_iff (BoundaryMixed.realizes_frame D _ _ U b)).mpr
    (.of_forall (actual_mono u U h))

theorem fills (h:A⊔B=⊤):place.limit (formal u U A⊔formal u U B)=⊤:=by
  let j:=(BoundaryMixed.realizes_frame D _ _ U a).sup (BoundaryMixed.realizes_frame D _ _ U b)
  have e':formal u U A⊔formal u U B=BoundarySpaces.constantSpace ⊤:=
    (j.eq_iff (Realizes.constant ⊤)).mpr (Filter.Eventually.mono (BoundaryDisc.near (c:=c/e)) fun z hz=>by
      change u.Actual U A z⊔u.Actual U B z=⊤
      rw [←splits,h,full _ _ hz])
  rw [e',BoundarySpaces.constant_limit]

end d48sum

/-!
## Choosing common punctures and unipotent charts
-/

section d48near

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryInvariance (Frame)
open BoundarySpaces (Realizes)
open BoundaryLattice (place)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  {c:ℝ}(u:Frame D c)(v:Frame E c)
  {e:ℕ}{he:0<e}(U:u.Chart he {0})(Y:v.Chart he {0})

open RelativeBetti.Monodromy (exponent positive)
variable {b:ℝ}(g:C(punctured b,Point S))
def Align:=Near g u.C.U u.A.toGerm ∧ ∀z∈BoundaryDisc.puncture c,∃h:z∈punctured b,g ⟨z,h⟩=u.p z

theorem aligned (ha:Align u g)(hb:Align v g):BoundaryProjection.Map.Relates u v:=by
  intro z hz
  obtain ⟨h,a⟩:=ha.2 z hz
  obtain ⟨_,d⟩:=hb.2 z hz
  exact a.symm.trans d

theorem frames (hg:Meromorphic g):∀ᶠc in atBot,∃t:Frame D c,Align t g:=by
  obtain ⟨J,B,hb⟩:=BoundaryMixed.chart D.image hg
  have hj:∀ᶠz in 𝓝[≠] 0,∃h:z∈punctured b,g ⟨z,h⟩=BoundaryInvariance.pointOf J B z:=by
    filter_upwards [hb,BoundaryDisc.near (c:=b)] with z h t
    exact ⟨t,h t⟩
  filter_upwards [CurveTest.small B.analytic,BoundaryRegular.solutions B J.t (J.matrix D.image.F),
      CurveTest.small hj] with c hc hs ht
  exact ⟨⟨J,⟨B,hc⟩,hs.some⟩,hb,fun z hz=>ht z hz.1 hz.2⟩

theorem multiples (he:0<e)(h:exponent u.r∣e):Nonempty (u.Chart he {0}):=by
  apply BoundaryRegular.unipotent _ (BoundaryMixed.rational D _) u.Y
  obtain ⟨j,rfl⟩:=h
  rw [pow_mul]
  exact ⟨_,AdmissibleLog.power_nil (BoundaryTransport.uniform_bound D u.C u.A u.Y) _⟩

end d48near

/-!
## A specialization map carrying the span of a source pair of steps
-/

section d48inc

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy (forms cycles punctured)
open RelativeBetti.DiscMonodromy (Meromorphic Near)
open MixedComparison (V)
open HodgeWeights (Flag)
open Schemes (Point)
open BoundaryProjection (Map)
variable {S:Schemes.Space}[Smooth S.hom]{P Q:Pair S}

open BoundaryInvariance (Frame)
open BoundarySpaces (Realizes)
open BoundaryLattice (place)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
  {c:ℝ}(u:Frame D c)(v:Frame E c)
  {e:ℕ}{he:0<e}(U:u.Chart he {0})(Y:v.Chart he {0})

variable (f:Map P Q){a:BoundaryProjection.Map.MatrixOf u v}(h:f.Connects u v a)
  {A B:Flag P}{L M:Flag Q}

include h
theorem maps (hx:HodgeFlags.Step D.image A)(hy:HodgeFlags.Step E.image L)(hi:f.sub A≤L):
    (u.Limit U A).map a≤v.Limit Y L:=by
  apply BoundaryProjection.below a (BoundaryMixed.realizes_frame D _ _ U hx)
    (BoundaryMixed.realizes_frame E _ _ Y hy)
  filter_upwards [f.actual u v U Y h BoundaryLattice.zero_separate A] with z hz
  exact hz.le.trans (actual_mono v Y hi z)

theorem ranges (hx:HodgeFlags.Step D.image A)(hy:HodgeFlags.Step D.image B)
    (hr:HodgeFlags.Step E.image L)(hs:HodgeFlags.Step E.image M)(ht:f.sub A≤L)(hq:f.sub B≤M)
    (hu:A⊔B=⊤)(hd:BoundarySpaces.StableDimension (u.Actual U A) (u.Actual U B) (u.Limit U A) (u.Limit U B)):
    a.range≤v.Limit Y L⊔v.Limit Y M:=by
  have e':u.Limit U A⊔u.Limit U B=⊤:=
    ((BoundaryProjection.stable_iff (BoundaryMixed.realizes_frame D _ _ U hx)
      (BoundaryMixed.realizes_frame D _ _ U hy)).mp hd).trans (fills u U hx hy hu)
  rw [←Submodule.map_top,←e',Submodule.map_sup]
  exact sup_le_sup (maps u v U Y f h hx hr ht) (maps u v U Y f h hy hs hq)

include U in
theorem reached {z:ℂ}(hz:z∈BoundaryDisc.puncture (c/e)):v.Actual Y (f.sub ⊤) z=a.range:=by
  rw [←f.fibers u v U Y h BoundaryLattice.zero_separate _ hz,full _ _ hz,Submodule.map_top]

end d48inc

end
end SharpPeriods.BoundarySpan
