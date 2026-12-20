module

public import PeriodHodgeSystem.Charts
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-! # Coordinates on a graded piece of a finite filtration -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open Hodge
variable {V : Type*} [AddCommGroup V] [Module ℂ V] (low high : Submodule ℂ V)

/-- A splitting of a filtration at one fiber. The projection extends
to the ambient vector space, with prescribed kernel inside the step. -/
structure Slice where
  d : ℕ
  lift : Vec d →ₗ[ℂ] V
  proj : V →ₗ[ℂ] Vec d
  high_mem : ∀ w, lift w ∈ high
  id : ∀ w, proj (lift w) = w
  kernel_iff : ∀ v ∈ high, proj v = 0 ↔ v ∈ low

theorem coordinate_slice [FiniteDimensional ℂ V] : Nonempty (Slice low high) := by
  let W := low.comap high.subtype
  let e := (Module.finBasis ℂ (high ⧸ W)).equivFun
  let a := e.toLinearMap.comp W.mkQ
  have h : Surjective a := e.surjective.comp W.mkQ_surjective
  obtain ⟨s,hs⟩ := a.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h)
  obtain ⟨q,hq⟩ := a.exists_extend
  have he (x : high) : q x = a x := LinearMap.congr_fun hq _
  refine ⟨⟨_,high.subtype.comp s,q,fun x => (s x).property,?_,?_⟩⟩
  · intro w
    exact (he (s w)).trans (LinearMap.congr_fun hs w)
  intro x hx
  let y : high := ⟨x,hx⟩
  change q y = 0 ↔ y ∈ W
  rw [he,show a y = e (W.mkQ y) from rfl,map_eq_zero_iff e e.injective,← LinearMap.mem_ker,W.ker_mkQ]

namespace Slice
variable {low high} (s : Slice low high)

theorem remainder (x : V) (hx : x ∈ high) : x - s.lift (s.proj x) ∈ low := by
  apply (s.kernel_iff _ (high.sub_mem hx (s.high_mem _))).mp
  rw [map_sub,s.id,sub_self]

theorem adapted : Adapted low high s.lift where
  mem := s.high_mem
  independent x hx := (s.id x).symm.trans ((s.kernel_iff _ (s.high_mem _)).mpr hx)
  spans x hx := ⟨_,s.remainder x hx⟩

theorem step (L : Submodule ℂ V) (hl : low ≤ L) (hh : L ≤ high) (x : V) (hx : x ∈ L) :
    s.lift (s.proj x) ∈ L := by
  simpa using L.sub_mem hx (hl (s.remainder x (hh hx)))

end Slice

end SharpPeriods.HodgeBundles


end

/-! ## Holomorphic retractions onto algebraically generated subspaces -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open Hodge
variable {r d s : ℕ} {z : ℂ}

abbrev Hom (r d : ℕ) := Vec r →L[ℂ] Vec d

def Projection (S : ℂ → Submodule ℂ (Vec r)) (W : Submodule ℂ (Vec r)) (z : ℂ) :=
  ∃ P : ℂ → Hom r r, AnalyticAt ℂ P z ∧
    (∀ᶠ y in 𝓝 z, (∀ v, P y v ∈ S y) ∧ ∀ v ∈ S y, P y v = v) ∧ ∀ v, deriv P z v ∈ W

private theorem analytic {f : ℂ → Hom r d} {g : ℂ → Hom s r}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z) : AnalyticAt ℂ (fun y => (f y).comp (g y)) z := by
  have h : ∀ᶠ y in 𝓝 z, DifferentiableAt ℂ (fun y => (f y).comp (g y)) y :=
    (hf.eventually_analyticAt.and hg.eventually_analyticAt).mono fun _ t =>
      t.1.differentiableAt.clm_comp t.2.differentiableAt
  exact (show DifferentiableOn ℂ _ {y | DifferentiableAt ℂ (fun y => (f y).comp (g y)) y} from
    fun _ hy => hy.differentiableWithinAt).analyticAt h

theorem projection {S : ℂ → Submodule ℂ (Vec r)} {W : Submodule ℂ (Vec r)} {M : ℂ → Hom d r}
    (hm : AnalyticAt ℂ M z) (hi : Injective (M z)) (hr : ∀ᶠ w in 𝓝 z, (M w).toLinearMap.range = S w)
    (hsub : S z ≤ W) (hd : ∀ v, deriv M z v ∈ W) : Projection S W z := by
  obtain ⟨t,ht⟩ := (M z).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let p := t.toContinuousLinearMap
  let A := fun w => p.comp (M w)
  have he : A z = 1 := by
    apply ContinuousLinearMap.ext
    intro v
    exact LinearMap.congr_fun ht v
  have hA : AnalyticAt ℂ A z := analytic analyticAt_const hm
  have hu : IsUnit (A z) := he.symm ▸ isUnit_one
  let J := fun w => (Ring.inverse (A w)).comp p
  have hJ : AnalyticAt ℂ J z := by
    obtain ⟨u,hv⟩ := hu
    have ha : AnalyticAt ℂ Ring.inverse (A z) := by rw [← hv]; exact analyticAt_inverse u
    exact analytic (ha.comp hA) analyticAt_const
  let P := fun w => (M w).comp (J w)
  refine ⟨P,analytic hm hJ,?_,?_⟩
  · filter_upwards [hr,hA.continuousAt.eventually (Units.isOpen.eventually_mem hu)] with w he hw
    rw [← he]
    refine ⟨fun v => ⟨_,rfl⟩,?_⟩
    rintro v ⟨u,rfl⟩
    have eqn := DFunLike.congr_fun (Ring.inverse_mul_cancel (A w) hw) u
    exact congrArg (M w) eqn
  intro v
  have ht := (hm.differentiableAt.hasDerivAt.clm_comp hJ.differentiableAt.hasDerivAt).deriv
  change deriv (fun w => (M w).comp (J w)) z v ∈ W
  rw [ht]
  exact W.add_mem (hd _) (hsub (hr.self_of_nhds ▸ LinearMap.mem_range_self (M z).toLinearMap _))

variable {low high : Submodule ℂ (Vec r)} (T : Slice low high)

theorem Projection.descend {S : ℂ → Submodule ℂ (Vec r)} {W : Submodule ℂ (Vec r)}
    (h : Projection S W z) (hs : ∀ᶠ w in 𝓝 z, low ≤ S w ∧ S w ≤ high) (hl : low ≤ W) (hh : W ≤ high) :
    Projection (fun w => (S w).comap T.lift) (W.comap T.lift) z := by
  obtain ⟨P,hp,he,hd⟩ := h
  let f := T.lift.toContinuousLinearMap
  let g := T.proj.toContinuousLinearMap
  let R := fun w => g.comp ((P w).comp f)
  refine ⟨R,analytic analyticAt_const (analytic hp analyticAt_const),?_,?_⟩
  · filter_upwards [he,hs] with w hw ht
    refine ⟨fun v => T.step (S w) ht.1 ht.2 _ (hw.1 _),fun v hv => ?_⟩
    change T.proj (P w (T.lift v)) = v
    rw [hw.2 _ hv,T.id]
  have hder : deriv R z = g.comp ((deriv P z).comp f) := by
    have h' := ((hasDerivAt_const z g).clm_comp (hp.differentiableAt.hasDerivAt.clm_comp (hasDerivAt_const z f))).deriv
    simpa only [ContinuousLinearMap.zero_comp,ContinuousLinearMap.comp_zero,zero_add,add_zero] using h'
  intro v
  rw [hder]
  exact T.step W hl hh _ (hd _)

end SharpPeriods.HodgeBundles


end

/-! ## Holomorphic projectors in the coordinates of a weight quotient -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.HodgeBundles

open Hodge Matrix Exponential
open scoped Matrix.Norms.Operator
variable {r d : ℕ} {z : ℂ}

/-- Matrix representation in the fixed coordinate basis. -/
def entries (r : ℕ) : Hom r r →L[ℂ] Mat r :=
  (LinearMap.toMatrix'.toLinearMap.comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

theorem as_matrix (Q : Hom r r) (v : Vec r) : entries r Q *ᵥ v = Q v :=
  LinearMap.toMatrix'_mulVec Q.toLinearMap v

theorem Projection.step {S : ℕ → ℂ → Submodule ℂ (Vec r)} {j : ℕ}
    (h : Projection (S (j+1)) (S j z) z) : HolomorphicStep (fun k w v => v ∈ S k w) j z := by
  obtain ⟨P,hp,he,hd⟩ := h
  let R := entries r ∘ P
  refine ⟨R,((entries r).analyticAt _).comp hp,?_,?_⟩
  · filter_upwards [he] with w hw
    constructor
    · apply Matrix.ext_iff_mulVec.mpr
      intro v
      simp only [R,Function.comp_apply,← mulVec_mulVec,as_matrix]
      exact hw.2 _ (hw.1 _)
    intro v
    change entries r (P w) *ᵥ v = v ↔ _
    rw [as_matrix]
    exact ⟨fun h => h ▸ hw.1 v,hw.2 v⟩
  have hh : deriv R z = entries r (deriv P z) :=
    ((entries r).hasFDerivAt.comp_hasDerivAt z hp.differentiableAt.hasDerivAt).deriv
  intro v
  rw [hh,as_matrix]
  exact hd v

end SharpPeriods.HodgeBundles
