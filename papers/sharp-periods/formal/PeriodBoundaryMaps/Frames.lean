module

public import PeriodBoundaryDense.Theorem
public import PeriodMixedInverseImage.Grade

@[expose] public section

/-!
# The two admissibility tests and the actual relative filtration are preserved
-/

namespace SharpPeriods.BoundaryMaps

open Set Function Filter Topology Matrix CategoryTheory AlgebraicGeometry GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Pullback of actual flat frames on the logarithmic half-plane
-/

section d29flat

open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)

def Agrees (W:Flag P)(V:Flag Q) := ∀x,V x=(W (Schemes.along i x)).comap (base C x).toLinearMap

section
variable {A B:Type}{V:A→Type}{W:B→Type}[∀x,AddCommGroup (V x)][∀x,Module ℂ (V x)]
  [∀x,AddCommGroup (W x)][∀x,Module ℂ (W x)] (f:A→B) (L:∀x,V x≃ₗ[ℂ]W (f x))

theorem shifted {x y:A}{a:V x}{b:V y}
    (h:x=y)(e:HEq a b) : HEq (L x a) (L y b) := by
  subst y
  exact heq_of_eq (congrArg (L x) (eq_of_heq e))

def imageFrame {r:ℕ}{M:Exponential.Mat r}(u:CoverFrame V M) : CoverFrame W M where
  p := f ∘ u.p
  b z := (u.b z).trans (L (u.p z))
  periodic z hz := congrArg f (u.periodic z hz)
  shift z hz v := shifted f L (u.periodic z hz) (u.shift z hz v)
end

def forward {r:ℕ}{M:Exponential.Mat r}(u:CoverFrame (MixedComparison.V Q) M) :
    CoverFrame (MixedComparison.V P) M :=
  imageFrame (V:=MixedComparison.V Q) (W:=MixedComparison.V P) (Schemes.along i) (base C) u

theorem forward_flat {r:ℕ}{M:Exponential.Mat r}(u:CoverFrame (MixedComparison.V Q) M)
    (hu:u.Flat Q.germs)(hc:∀z∈upper,ContinuousAt u.p z) : (forward C u).Flat P.germs := by
  intro z hz v
  obtain ⟨a,ha,he⟩ := hu z hz v
  obtain ⟨b,hb,_,hg⟩ := MixedInverseImage.origin C a ha
  refine ⟨b,hb,?_⟩
  filter_upwards [he,(hc _ hz).eventually hg] with w hw eg
  exact (congrArg (base C _) hw).trans eg.symm

variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {c:ℝ}(u:BoundaryInvariance.Frame E c)(v:BoundaryInvariance.Frame D c)
abbrev Iso := Vec u.r ≃ₗ[ℂ] Vec v.r
def Relates := ∀z∈BoundaryDisc.puncture c,Schemes.along i (u.p z)=v.p z
abbrev Connects (a:Iso u v) := Same (forward C u.cover) v.cover a

theorem identify (h:Relates (i:=i) u v) : ∃!a:Iso u v,Connects C u v a := by
  have go := RelativeBetti.Local.system P.space P.degree P.stable (RelativeBetti.contracts_scheme Y).joins
  have ht : BoundaryInvariance.Unique P.germs := fun _ _ hx _ hy e=>go.unique hx hy e
  have hc : ∀z∈upper,ContinuousAt u.cover.p z :=
    fun _ hz=>HodgeComparison.curve_continuous ((BoundaryTransport.pull E u.C u.A u.Y).analytic _ hz)
  have hf := forward_flat C u.cover (E.image.identify.cover_flat _) hc
  apply BoundaryInvariance.identify _ _ _ ht hf (D.image.identify.cover_flat _)
  · intro z hz
    exact h _ ⟨Complex.exp_ne_zero _,by rw [Complex.norm_exp,Real.exp_lt_exp];exact AlgebraicBundle.Arc.left hz⟩
  exact fun z hz=>(Schemes.continuous_along i).continuousAt.comp (hc z hz)

end d29flat

/-!
## Exact comparison on canonical extensions and limiting flags
-/

section d29lim

open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {c:ℝ}(u:BoundaryInvariance.Frame E c)(v:BoundaryInvariance.Frame D c)
    {e:ℕ}{he:0<e} {I:Set ℚ}(U:u.Chart he I)(V:v.Chart he I)
    {a:Iso u v} (h:Connects C u v a)(hs:BoundaryLattice.Separate I)


include h hs
theorem intertwines : entries a*V.B=U.B*entries a ∧
    ∀z,entries a*BoundaryDisc.power V.B z=BoundaryDisc.power U.B z*entries a :=
  BoundaryInvariance.intertwines a (fun w=>by simpa only [mulVec_transpose] using h.deck _ _ w)
    hs U.labels V.labels U.deck V.deck

theorem residue (x:Vec u.r) : a (U.B.vecMulLinear x)=V.B.vecMulLinear (a x) := by
  change a (x ᵥ* U.B)=a x ᵥ* V.B
  rw [←entries_apply,←entries_apply,vecMul_vecMul,vecMul_vecMul,(intertwines C u v U V h hs).1]

variable {B:Flag P}{A:Flag Q}(ha:Agrees C B A)
include ha
theorem actual : act a ∘ u.Actual U A =ᶠ[𝓝[≠] 0] v.Actual V B := by
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz
  obtain ⟨t,ht,hw⟩ := BoundaryTransport.logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  have hc : (A _).comap (u.cover.b t).toLinearMap=(B _).comap ((forward C u.cover).b t).toLinearMap := by rw [ha];rfl
  rw [Function.comp_apply,u.reads U hz ht hw,v.reads V hz ht hw,commutes a ((intertwines C u v U V h hs).2 _),
    hc,act,h.space _ _ B ht]

theorem central (hd:HodgeFlags.Step D.image B)(hE:HodgeFlags.Step E.image A) :
    act a (u.Limit U A)=v.Limit V B :=
  (BoundaryMixed.extends_frame D _ _ V hd _).mp
    (extensions a ((BoundaryMixed.extends_frame E _ _ U hE _).mpr rfl) (actual C u v U V h hs ha))

end d29lim

/-!
## The two admissibility tests and the actual relative filtration are preserved
-/

section d29both

open RelativeBetti.DiscMonodromy (Near)
open scoped Classical AlgebraicGeometry Schemes
open BoundaryInvariance
open Hodge (CoverFrame upper Vec)
open MixedInverseImage (base)
open HodgeWeights (Flag)
variable {X Y:Schemes.Space}[Smooth X.hom][Smooth Y.hom]{P:Pair Y}{Q:Pair X}
  {i:X⟶Y}(C:GeometricComparison.Compatible P Q i)
variable {d s:ℤ}{D:PerversePeriods.Realization P d}{E:PerversePeriods.Realization Q s}
    {c:ℝ}(u:BoundaryInvariance.Frame E c)(v:BoundaryInvariance.Frame D c)
    {e:ℕ}{he:0<e} {I:Set ℚ}(U:u.Chart he I)(V:v.Chart he I)
    {a:Iso u v} (h:Connects C u v a)(hs:BoundaryLattice.Separate I)

variable {l:ℕ}{k:ℕ→ℤ}(T:MixedFlags.System P l k)(S:MixedFlags.System Q l k)
  (hd:MixedFlags.Accepted T D)(hg:MixedFlags.Accepted S E)

def Matches := (∀p,Agrees C (T.G p) (S.G p)) ∧ ∀j,Agrees C (T.W j) (S.W j)
variable (hw:Matches C T S)
include h hs hd hg hw in
theorem free : u.Free S U ↔ v.Free T V := by
  rw [Frame.Free,Frame.Free,BoundaryMixed.rank_iff _ _ _ _ U hg,BoundaryMixed.rank_iff _ _ _ _ V hd]
  refine forall_congr' fun i=>forall_congr' fun p=>?_
  have q := central C u v U V h hs (hw.1 p) (hd.filtered.step p) (hg.filtered.step p)
  have b := central C u v U V h hs (hw.2 i) (BoundaryMixed.weight _ hd i) (BoundaryMixed.weight _ hg i)
  exact (stable a (P:=u.Limit U (S.G p)) (Q:=u.Limit U (S.W i))
    (actual C u v U V h hs (hw.1 p)) (actual C u v U V h hs (hw.2 i))).trans (by rw [q,b])

variable (A:u.Chart he {0})(B:v.Chart he {0})
abbrev Relative (M:ℤ→Submodule ℂ (Vec v.r)) := BoundaryTransport.R D v.C v.A v.Y T B M
include h hd hg hw in
theorem compare :
    ((∃M,Relative u S A M) ↔ ∃M,Relative v T B M) ∧
    ∀M,Relative u S A M ↔ Relative v T B (act a ∘ M) := by
  have he (j) (x:Vec u.r) : a x∈v.Limit B (T.W j) ↔ x∈u.Limit A (S.W j) := by
    rw [←central C u v A B h BoundaryLattice.zero_separate (hw.2 j) (BoundaryMixed.weight _ hd j)
      (BoundaryMixed.weight _ hg j),act,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  have hr (x:Vec u.r) : a (A.B.vecMulLinear x) = (1:ℂ) • B.B.vecMulLinear (a x) :=
    (residue C u v A B h BoundaryLattice.zero_separate x).trans (one_smul _ _).symm
  exact (BoundaryNearby.transport a (BoundaryConnection.chain T D hd _ _ B)
    (BoundaryNearby.residue_nil D v.C v.A v.Y B) one_ne_zero hr he).2.2

open BoundaryNearby (GoodF GoodN)
abbrev equivalent := (GoodF S E u.C u.A.toGerm.germ ↔ GoodF T D v.C v.A.toGerm.germ) ∧
    (GoodN S E u.C u.A.toGerm.germ ↔ GoodN T D v.C v.A.toGerm.germ)
include hd in
theorem log_iff : GoodN T D v.C v.A.toGerm.germ ↔ ∃M,Relative v T B M := by
  obtain ⟨t,f,hf⟩ := (BoundaryMixed.represent v.C.U v.A.toGerm).exists
  have hv : Near f v.C.U v.A.toGerm := .of_forall fun z hz=>hf ⟨z,hz⟩
  exact (BoundaryNearby.disc T D hd _ _ f hv).2.symm.trans (BoundaryTransport.all D _ _ _ T hd B f hv).1

include hd hg hw in
theorem tests (h : Relates (i:=i) u v) : equivalent u v T S := by
  obtain ⟨a,h,_⟩ := identify C u v h
  obtain ⟨A⟩ := u.uniform
  have hv : Nonempty (v.Chart (RelativeBetti.Monodromy.positive u.r) {0}) := by
    simp only [show u.r=v.r from same_rank a]
    exact v.uniform
  obtain ⟨B⟩ := hv
  constructor
  · rw [←BoundaryNearby.freeness S E hg,←BoundaryNearby.freeness T D hd,
        BoundaryMixed.unipotent S E _ _ hg A,BoundaryMixed.unipotent T D _ _ hd B]
    exact free C u v A B h BoundaryLattice.zero_separate T S hd hg hw
  rw [log_iff u S hg A,log_iff v T hd B]
  exact (compare C u v h T S hd hg hw A B).1

end d29both

end
end SharpPeriods.BoundaryMaps
