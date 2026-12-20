module

public import PeriodBoundaryProjection.Frames

@[expose] public section

/-!
# All regular realizations of a map on cycles use the same limiting linear map
-/

namespace SharpPeriods.BoundaryProjection

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## The kernel criterion for exact limiting images
-/

section d30image

open scoped Classical CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K)
open BoundaryLattice (place)
open BoundarySpaces (Sub Family Realizes StableDimension)
open Module (finrank)
open Hodge (Vec)
variable {r s:ℕ}{L M:Sub K r}{D E:Sub K s}{V W:Family r}{X Y:Family s}
  (f:Vec r→ₗ[ℂ]Vec s)
theorem dimensions (h:Realizes L V) :
    ∀ᶠz in 𝓝[≠] 0,finrank ℂ (V z)=finrank ℂ (place.limit L) := by
  rw [place.rank];exact h.rank

theorem below (h:Realizes L V)(g:Realizes D X)(he:∀ᶠ z in 𝓝[≠] 0, (V z).map f≤X z) :
    (place.limit L).map f≤place.limit D := by
  obtain ⟨n,u,hu,_,hv,he'⟩ := (h.extends_iff _).mpr rfl
  rw [←hv,Submodule.map_le_iff_le_comap,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  refine g.value (((LinearMap.toContinuousLinearMap f).analyticAt _).comp (hu i)) ?_
  filter_upwards [he,he'] with z hz he
  rw [he] at hz
  exact hz ⟨_,Submodule.subset_span (mem_range_self i),rfl⟩

theorem image_rank (S:Sub ℂ r) : finrank ℂ (S.map f)+finrank ℂ ↥(S⊓f.ker)=finrank ℂ S := by
  have e:(f.domRestrict S).ker.map S.subtype=S⊓f.ker:=by
    ext x
    exact ⟨fun ⟨v,h,hv⟩=>hv ▸ ⟨v.property,h⟩,fun ⟨a,b⟩=>⟨⟨x,a⟩,b,rfl⟩⟩
  rw [←e,Submodule.finrank_map_subtype_eq,←LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem exact_iff (h:Realizes L V)(g:Realizes D X)(he:∀ᶠ z in 𝓝[≠] 0, (V z).map f=X z) :
    (place.limit L).map f=place.limit D ↔ StableDimension V (fun _=>f.ker) (place.limit L) f.ker := by
  have ht:=below f h g (he.mono fun _ e=>e.le)
  have hv:=image_rank f (place.limit L)
  have ha : ∀ᶠ z in 𝓝[≠] 0,finrank ℂ (place.limit D)+finrank ℂ ↥(V z⊓f.ker)=finrank ℂ (place.limit L) := by
    filter_upwards [he,dimensions h,dimensions g] with z hz a b
    rw [←a,←b,←hz]
    exact image_rank f _
  constructor
  · intro e
    rw [e] at hv
    exact ha.mono fun z hz=>Nat.add_left_cancel (hz.trans hv.symm)
  intro hb
  obtain ⟨z,hz,e⟩:=(ha.and hb).exists
  rw [e] at hz
  exact Submodule.eq_of_le_of_finrank_eq ht (Nat.add_right_cancel (hv.trans hz.symm))

theorem exact_of_kernel (h:Realizes L V)(g:Realizes D X)(he:∀ᶠ z in 𝓝[≠] 0, (V z).map f=X z)
    (hk:∀ᶠ z in 𝓝[≠] 0,f.ker≤V z) : (place.limit L).map f=place.limit D := by
  have hv:f.ker≤place.limit L:=fun _ hx=>h.value analyticAt_const (hk.mono fun _ hz=>hz hx)
  apply (exact_iff f h g he).mpr
  filter_upwards [hk] with z hz
  rw [inf_eq_right.mpr hz,inf_eq_right.mpr hv]

theorem limit_mono {A B:Sub K r}(h:A≤B) : place.limit A ≤ place.limit B :=
  Submodule.map_mono (Submodule.comap_mono h)

theorem stable_iff (h:Realizes L V)(k:Realizes M W) :
    StableDimension V W (place.limit L) (place.limit M) ↔
      place.limit L⊔place.limit M=place.limit (L⊔M) := by
  have hv:=Submodule.finrank_sup_add_finrank_inf_eq (place.limit L) (place.limit M)
  have ha : ∀ᶠ z in 𝓝[≠] 0,finrank ℂ (place.limit (L⊔M)) + finrank ℂ ↥(V z⊓W z)=
      finrank ℂ (place.limit L) + finrank ℂ (place.limit M) := by
    filter_upwards [dimensions (h.sup k),dimensions h,dimensions k] with z hz a b
    rw [←a,←b,←hz]
    exact Submodule.finrank_sup_add_finrank_inf_eq _ _
  constructor
  · intro hb
    obtain ⟨z,hz,e⟩:=(ha.and hb).exists
    rw [e] at hz
    exact Submodule.eq_of_le_of_finrank_eq (sup_le (limit_mono le_sup_left) (limit_mono le_sup_right))
      (Nat.add_right_cancel (hv.trans hz.symm))
  intro e
  rw [e] at hv
  exact ha.mono fun z hz=>Nat.add_left_cancel (hz.trans hv.symm)

end d30image

/-!
## A sufficient condition for strictness on projected pairs of flags
-/

section d30proj

open scoped Classical CurveTest CurveTest.DiscGerm
open CurveTest.DiscGerm (K)
open BoundaryLattice (place)
open BoundarySpaces (Sub Family Realizes StableDimension)
open Module (finrank)
open Hodge (Vec)
variable {r s:ℕ}{L M:Sub K r}{D E:Sub K s}{V W:Family r}{X Y:Family s}
  (f:Vec r→ₗ[ℂ]Vec s)
theorem zero (h:Realizes L V) : ∀ᶠ z in 𝓝[≠] 0,V z=⊥ ↔ place.limit L=⊥ :=
  (dimensions h).mono fun z e=>by rw [←Submodule.finrank_eq_zero,←Submodule.finrank_eq_zero,e]

theorem projected (h:Realizes L V) (k:Realizes M W)(g:Realizes D X)(t:Realizes E Y)
    (he:∀ᶠ z in 𝓝[≠] 0, (V z).map f=X z)(hu:∀ᶠ z in 𝓝[≠] 0, (W z).map f=Y z)
    (hs:StableDimension V W (place.limit L) (place.limit M))
    (hk:∀ᶠ z in 𝓝[≠] 0,X z=⊥ ∨ Y z=⊥ ∨ f.ker≤V z⊔W z) :
    StableDimension X Y (place.limit D) (place.limit E) := by
  by_cases hd:place.limit D=⊥
  · filter_upwards [zero g] with z hz
    rw [hd,hz.mpr hd,bot_inf_eq,bot_inf_eq]
  by_cases hg:place.limit E=⊥
  · filter_upwards [zero t] with z hz
    rw [hg,hz.mpr hg,inf_bot_eq,inf_bot_eq]
  have hv : ∀ᶠ z in 𝓝[≠] 0,f.ker≤V z⊔W z := by
    filter_upwards [hk,zero g,zero t] with z hz a b
    exact (hz.resolve_left (mt a.mp hd)).resolve_left (mt b.mp hg)
  have hy : ∀ᶠ z in 𝓝[≠] 0,(V z⊔W z).map f=X z⊔Y z := by
    filter_upwards [he,hu] with z a b
    rw [Submodule.map_sup,a,b]
  apply (stable_iff g t).mpr
  refine le_antisymm (sup_le (limit_mono le_sup_left) (limit_mono le_sup_right)) ?_
  rw [←exact_of_kernel f (h.sup k) (g.sup t) hy hv,←(stable_iff h k).mp hs,Submodule.map_sup]
  exact sup_le_sup (below f h g (he.mono fun _ e=>e.le)) (below f k t (hu.mono fun _ e=>e.le))

theorem exact_parallel (h:Realizes L V)(g:Realizes D X)(he:∀ᶠ z in 𝓝[≠] 0, (V z).map f=X z)
    (hc:∃v,V=ᶠ[𝓝[≠] 0] fun _=>v) : (place.limit L).map f=place.limit D := by
  obtain ⟨v,hv⟩:=hc
  have h' := (h.eq_iff (Realizes.constant v)).mpr hv
  apply (exact_iff f h g he).mpr
  rw [h',BoundarySpaces.constant_limit]
  filter_upwards [hv] with z hz
  rw [hz]

end d30proj

/-!
## All regular realizations of a map on cycles use the same limiting linear map
-/

section d30coh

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

abbrev MatrixOf := Vec u.r→ₗ[ℂ]Vec v.r
def Relates := ∀z∈BoundaryDisc.puncture c,u.p z=v.p z
abbrev Connects (a:MatrixOf u v) := Same u.cover v.cover f.field a

theorem identify (h:Relates u v) : ∃!a:MatrixOf u v,f.Connects u v a := by
  have go := RelativeBetti.Local.system Q.space Q.degree Q.stable (RelativeBetti.contracts_scheme S).joins
  have ht : BoundaryInvariance.Unique Q.germs := fun _ _ hx _ hy e=>go.unique hx hy e
  apply BoundaryProjection.identify P.germs Q.germs _ _ _ ht (fun _ _ ha=>f.germs _ ha)
    (D.image.identify.cover_flat _) (E.image.identify.cover_flat _)
  · intro z hz
    exact h _ ⟨Complex.exp_ne_zero _,by rw [Complex.norm_exp,Real.exp_lt_exp];exact AlgebraicBundle.Arc.left hz⟩
  exact fun _ hz=>HodgeComparison.curve_continuous ((BoundaryTransport.pull D u.C u.A u.Y).analytic _ hz)

theorem common : ∃(e:ℕ)(he:0<e),Nonempty (u.Chart he {0}) ∧ Nonempty (v.Chart he {0}) := by
  have h:=RelativeBetti.Monodromy.positive u.r
  have t:=RelativeBetti.Monodromy.positive v.r
  refine ⟨_,mul_pos h t,BoundaryRegular.unipotent _ (BoundaryMixed.rational D _) u.Y _ ?_,
    BoundaryRegular.unipotent _ (BoundaryMixed.rational E _) v.Y _ ?_⟩
  · rw [pow_mul]
    exact ⟨_,AdmissibleLog.power_nil (BoundaryTransport.uniform_bound D u.C u.A u.Y) _⟩
  rw [Nat.mul_comm,pow_mul]
  exact ⟨_,AdmissibleLog.power_nil (BoundaryTransport.uniform_bound E v.C v.A v.Y) _⟩

variable {e:ℕ}{he:0<e} {I:Set ℚ}(U:u.Chart he I)(Y:v.Chart he I)
  {a:MatrixOf u v} (h:f.Connects u v a)(hs:BoundaryLattice.Separate I)

include h hs
theorem intertwines : Inter a U.B Y.B := by
  apply Inter.residue _ hs U.labels Y.labels
  rw [U.deck,Y.deck]
  have ht : Inter a u.Y.M v.Y.M := fun x=>by simpa only [mulVec_transpose] using h.deck _ _ _ x
  exact ht.pow e

theorem fibers (A:Flag P){z:ℂ}(hz:z∈BoundaryDisc.puncture (c/e)) :
    (u.Actual U A z).map a=v.Actual Y (f.sub A) z := by
  obtain ⟨t,ht,hw⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  rw [u.reads U hz ht hw,v.reads Y hz ht hw,((f.intertwines u v U Y h hs).power _).space,h.space _ _ _ A ht]

theorem actual (A:Flag P) : ∀ᶠ z in 𝓝[≠] 0, (u.Actual U A z).map a=v.Actual Y (f.sub A) z :=
  Filter.Eventually.mono (BoundaryDisc.near (c:=c/e)) fun _ hz=>f.fibers u v U Y h hs A hz

variable {A:Flag P}(hd:HodgeFlags.Step D.image A)(hg:HodgeFlags.Step E.image (f.sub A))
include hd hg
theorem central : (u.Limit U A).map a≤v.Limit Y (f.sub A) := below _
  (BoundaryMixed.realizes_frame D _ _ U hd) (BoundaryMixed.realizes_frame E _ _ Y hg)
  ((f.actual u v U Y h hs A).mono fun _ ht=>ht.le)

theorem exact_limit : (u.Limit U A).map a=v.Limit Y (f.sub A) ↔
    BoundarySpaces.StableDimension (u.Actual U A) (fun _=>a.ker) (u.Limit U A) a.ker :=
  exact_iff a (BoundaryMixed.realizes_frame D _ _ U hd) (BoundaryMixed.realizes_frame E _ _ Y hg)
    (f.actual u v U Y h hs A)

theorem flat_limit (ht:Hodge.Parallel P.germs (fun x v=>v∈A x)) :
    (u.Limit U A).map a=v.Limit Y (f.sub A) := by
  apply exact_parallel a (BoundaryMixed.realizes_frame D _ _ U hd) (BoundaryMixed.realizes_frame E _ _ Y hg)
    (f.actual u v U Y h hs A)
  exact ⟨_,Filter.Eventually.mono (BoundaryDisc.near (c:=c/e)) fun _ hz=>
    BoundaryTransport.untwisted D _ _ _ U ht hs hz⟩
end Map

end d30coh

end
end SharpPeriods.BoundaryProjection
