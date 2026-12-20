module

public import PeriodBoundaryInvariance.Frames
public import PeriodBoundaryTransport.Theorem

@[expose] public section

/-!
# The intrinsic test at the germ of a curve
-/

namespace SharpPeriods.BoundaryInvariance

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Comparing logarithmic charts for two regular realizations
-/

section d10real

open AlgebraicGeometry GeometricPeriods
open BoundaryTransport (Tube Wide)
open RelativeBetti.DiscMonodromy (Near Germ Meromorphic)
open RelativeBetti.Monodromy (punctured)
open scoped Classical AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d d' : ℤ} {l : ℕ} {k : ℕ→ℤ} {c:ℝ}
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization P d'}
structure Frame (D : PerversePeriods.Realization P d) (c:ℝ) where
  C : AlgebraicBundle.Chart D.image.M
  A : Tube C.ring c
  Y : BoundaryMixed.Solution D C A.toGerm c

namespace Frame
variable (u : Frame D c) (v : Frame E c)
abbrev r := u.C.r
abbrev p (z:ℂ) := AlgebraicBundle.Op.point u.C.U (u.A.point z)
abbrev cover := D.image.identify.cover (BoundaryTransport.pull D u.C u.A u.Y)
abbrev Flat := Hodge.Vec u.r ≃ₗ[ℂ] Hodge.Vec v.r
def Agree := ∀z∈BoundaryDisc.puncture c,u.p z=v.p z

theorem identification (h : u.Agree v) : ∃! a:u.Flat v,Same u.cover v.cover a := by
  have go := (RelativeBetti.Local.system P.space P.degree P.stable (RelativeBetti.contracts_scheme X).joins)
  have ht : Unique P.germs := fun _ _ hx _ hy e=>go.unique hx hy e
  apply identify _ _ _ ht (D.image.identify.cover_flat _) (E.image.identify.cover_flat _)
  · intro z hz
    exact h _ ⟨Complex.exp_ne_zero _,by rw [Complex.norm_exp,Real.exp_lt_exp];exact AlgebraicBundle.Arc.left hz⟩
  exact fun _ hz=>HodgeComparison.curve_continuous ((BoundaryTransport.pull D u.C u.A u.Y).analytic _ hz)

variable {e:ℕ}
abbrev Chart (he : 0<e) (I : Set ℚ) := BoundaryLattice.Chart (BoundaryDisc.ramify u.Y he) I
variable {he:0<e} {I : Set ℚ} (Q : u.Chart he I) (J : v.Chart he I)
  {a : u.Flat v} (h : Same u.cover v.cover a) (hs : BoundaryLattice.Separate I)

include h hs in
theorem intertwines : entries a*J.B=Q.B*entries a ∧
    ∀z,entries a*BoundaryDisc.power J.B z=BoundaryDisc.power Q.B z*entries a :=
  BoundaryInvariance.intertwines a (fun w=>by simpa only [mulVec_transpose] using h.deck _ _ w)
    hs Q.labels J.labels Q.deck J.deck

abbrev Actual (B : HodgeWeights.Flag P) := BoundaryMixed.actual D u.C u.A.toGerm Q B
abbrev Limit (B : HodgeWeights.Flag P) := BoundaryMixed.limit D u.C u.A.toGerm Q B

theorem reads {z t:ℂ} (hz : z∈BoundaryDisc.puncture (c/e)) (ht:0<t.im)
    (hw:AlgebraicBundle.Arc.logCoord c t=(e:ℂ)*Complex.log z) (B : HodgeWeights.Flag P) :
    u.Actual Q B z=((B _).comap (u.cover.b t).toLinearMap).map (BoundaryDisc.power Q.B (-Complex.log z)).vecMulLinear := by
  have hh := BoundaryTransport.spatial D.image u.C u.A u.Y ht B
  rw [hw,Complex.exp_nat_mul,Complex.exp_log hz.1] at hh
  change (BoundaryMixed.atFiber D.image u.C (u.A.point (z^e)) B).map
    (u.Y.Y ((e:ℂ)*Complex.log z) * BoundaryDisc.power Q.B (-Complex.log z)).vecMulLinear=_
  rw [BoundaryTransport.vec_product,←hh]
  rfl

include h hs
theorem exact_fibers (B : HodgeWeights.Flag P) {z : ℂ} (hz : z∈BoundaryDisc.puncture (c/e)) :
    act a (u.Actual Q B z)=v.Actual J B z := by
  obtain ⟨t,ht,hw⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  rw [u.reads Q hz ht hw,v.reads J hz ht hw,commutes a ((u.intertwines v Q J h hs).2 _),act,h.space _ _ B ht]

theorem actual (B : HodgeWeights.Flag P) : act a ∘ u.Actual Q B =ᶠ[𝓝[≠] 0] v.Actual J B :=
  Filter.Eventually.mono (BoundaryDisc.near (c:=c/e)) fun _ hz=>u.exact_fibers v Q J h hs B hz

theorem central (B : HodgeWeights.Flag P) (hd : HodgeFlags.Step D.image B) (hg : HodgeFlags.Step E.image B) :
    act a (u.Limit Q B)=v.Limit J B :=
  (BoundaryMixed.extends_frame E _ _ J hg _).mp
    (extensions a ((BoundaryMixed.extends_frame D _ _ Q hd _).mpr rfl) (u.actual v Q J h hs B))
end Frame

end d10real

/-!
## Freeness and independence of a chart
-/

section d10free

open AlgebraicGeometry GeometricPeriods
open BoundaryTransport (Tube Wide)
open RelativeBetti.DiscMonodromy (Near Germ Meromorphic)
open RelativeBetti.Monodromy (punctured)
open scoped Classical AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d d' : ℤ} {l : ℕ} {k : ℕ→ℤ} {c:ℝ}
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization P d'}
namespace Frame
variable (u : Frame D c) (v : Frame E c)
  (T : MixedFlags.System P l k) (hd : MixedFlags.Accepted T D) (hg : MixedFlags.Accepted T E)
  {e:ℕ} {he:0<e} {I:Set ℚ} (Q : u.Chart he I) (J : v.Chart he I)

abbrev Free := BoundaryMixed.Free T D u.C u.A.toGerm Q
abbrev Covered := BoundaryMixed.covered T D u.C u.A.toGerm.germ

include hd hg in
theorem free {a : u.Flat v} (h : Same u.cover v.cover a) (hs : BoundaryLattice.Separate I) :
    u.Free T Q ↔ v.Free T J := by
  rw [Free,Free,BoundaryMixed.rank_iff _ _ _ _ Q hd,BoundaryMixed.rank_iff _ _ _ _ J hg]
  refine forall_congr' fun i=>forall_congr' fun p=>?_
  have q := u.central v Q J h hs _ (hd.filtered.step p) (hg.filtered.step p)
  have b := u.central v Q J h hs _ (BoundaryMixed.weight _ hd i) (BoundaryMixed.weight _ hg i)
  exact (stable a (P:=u.Limit Q (T.G p)) (Q:=u.Limit Q (T.W i))
    (u.actual v Q J h hs (T.G p)) (u.actual v Q J h hs (T.W i))).trans (by rw [q,b])

theorem uniform : Nonempty (u.Chart (RelativeBetti.Monodromy.positive u.r) {0}) :=
  BoundaryRegular.unipotent u.A.toGerm (BoundaryMixed.rational D _) u.Y _
    ⟨u.r,BoundaryTransport.uniform_bound D u.C u.A u.Y⟩

include hd hg in
theorem covered (hh : u.Agree v) : u.Covered T ↔ v.Covered T := by
  obtain ⟨a,h,_⟩ := u.identification v hh
  obtain ⟨Q⟩ := u.uniform
  have hv : Nonempty (v.Chart (RelativeBetti.Monodromy.positive u.r) {0}) := by
    simp only [show u.r=v.r from same_rank a]
    exact v.uniform
  obtain ⟨J⟩ := hv
  exact (BoundaryMixed.unipotent T D _ _ hd Q).trans
    ((u.free v T hd hg Q J h BoundaryLattice.zero_separate).trans (BoundaryMixed.unipotent T E _ _ hg J).symm)
end Frame

end d10free

/-!
## The intrinsic test at the germ of a curve
-/

section d10desc

open AlgebraicGeometry GeometricPeriods
open BoundaryTransport (Tube Wide)
open RelativeBetti.DiscMonodromy (Near Germ Meromorphic)
open RelativeBetti.Monodromy (punctured)
open scoped Classical AlgebraicGeometry Schemes
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d d' : ℤ} {l : ℕ} {k : ℕ→ℤ} {c:ℝ}
  {D : PerversePeriods.Realization P d} {E : PerversePeriods.Realization P d'}
open AlgebraicBundle
variable (T : MixedFlags.System P l k) (hd : MixedFlags.Accepted T D) (hg : MixedFlags.Accepted T E)
  (C : Chart D.image.M) (G : Germ C.ring) (C' : Chart E.image.M) (G' : Germ C'.ring)
abbrev pointOf {r:ℤ} {A : PerversePeriods.Realization P r} (J:Chart A.image.M) (B:Germ J.ring) :=
  fun z=>Op.point J.U (B.point z)

include hd hg in
theorem overlap (v : pointOf C G=ᶠ[𝓝[≠] 0] pointOf C' G') :
    BoundaryMixed.covered T D C G.germ ↔ BoundaryMixed.covered T E C' G'.germ := by
  have hu := (CurveTest.small G.analytic).and (BoundaryRegular.solutions G C.t (C.matrix D.image.F))
  have hv := (CurveTest.small G'.analytic).and (BoundaryRegular.solutions G' C'.t (C'.matrix E.image.F))
  obtain ⟨b,⟨h,⟨Y⟩⟩,⟨h',⟨Z⟩⟩,e⟩ := (hu.and (hv.and (CurveTest.small v))).exists
  let u : Frame D b := ⟨C,⟨G,h⟩,Y⟩
  let v : Frame E b := ⟨C',⟨G',h'⟩,Z⟩
  exact u.covered v T hd hg fun z hz=>e z hz.1 hz.2

variable (f : C(punctured c,Schemes.Point X))
include hd hg in
theorem local_test (q : Near f C.U G) : BoundaryMixed.C1 T E f ↔ BoundaryMixed.covered T D C G.germ := by
  have test (J : Chart E.image.M) (B : Germ J.ring) (e : Near f J.U B) :=
    overlap T hd hg C G J B (by
      filter_upwards [q,e,BoundaryDisc.near (c:=c)] with z hz he hv
      exact (hz hv).symm.trans (he hv))
  constructor
  · intro ht
    obtain ⟨J,B,hj⟩ := BoundaryMixed.chart E.image ⟨_,_,q⟩
    exact (test J B hj).mpr (ht J B hj)
  exact fun ht J B hj=>(test J B hj).mp ht

include hd hg in
theorem invariant (h : Meromorphic f) : BoundaryMixed.C1 T D f ↔ BoundaryMixed.C1 T E f := by
  obtain ⟨J,B,hj⟩ := BoundaryMixed.chart D.image h
  exact (local_test T hd hd J B f hj).trans (local_test T hd hg J B f hj).symm

include hd hg in
theorem both : BoundaryMixed.Both T D ↔ BoundaryMixed.Both T E := by
  refine forall_congr' fun c=>forall_congr' fun f=>imp_congr_right fun hf=>?_
  exact and_congr_left' (invariant T hd hg f hf)

end d10desc

end
end SharpPeriods.BoundaryInvariance
