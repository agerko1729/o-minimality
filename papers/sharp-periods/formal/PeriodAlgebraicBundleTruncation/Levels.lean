module

public import PeriodAlgebraicBundleTruncation.Portions

@[expose] public section

/-! # Forms with zero relative image on one-dimensional base loci -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleSheet AlgebraicBundleCompare AlgebraicBundleGM AlgebraicBundleLine
open AlgebraicBundleTransport AlgebraicBundleRelative AlgebraicBundleStokes Weighted
open Filter MeasureTheory SharpLN.LN Cycles.Chains
open scoped Topology AffineRings
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
    {m n : ℕ} (D : Coframe.Coordinates ℂ K (Fin m)) (E : Emb R) {U : Set (Pt R)}
namespace Kernel
def Vanishes (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
    (v : Ω R) := (π K R).f v = 0
include D in
theorem decomp {v : Ω R} (hv : Vanishes K R v) :
    ∃ u : Fin m → Ω R,v = ∑ i,dx (t R D i) (u i) := by
  obtain ⟨u,hu⟩ := AlgebraicBundleRelative.kernel R D v hv
  exact ⟨u,hu.symm⟩
theorem spread (b : K) (v : Ω R) :
    dx (algebraMap K R b) v = ∑i,algebraMap K R (D.component i b) • dx (t R D i) v := by
  funext k
  rw [Finset.sum_apply]
  cases k with
  | zero =>
    change 0=∑i,algebraMap K R _ • (0 : DeRham.Omega ℂ R 0)
    simp only [smul_zero,Finset.sum_const_zero]
  | succ k =>
    change DeRham.wedge ℂ (embed K R b) k _ = _
    rw [wedge_expand R D]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
variable (T : DeRham.Sample ℂ R ℂ n)
theorem zero {v : Ω R} (hv : Vanishes K R v) (h : ∀i,T.tangent (t R D i)=0) : Weighted.at' T v=0 := by
  obtain ⟨u,rfl⟩ := decomp D hv
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [front T _ 0 0 ((h i).trans (zero_smul _ _).symm),zero_mul]
theorem double {v : Ω R} (hv : Vanishes K R v) (τ : R)
    (h : ∀i,∃u : ℂ,T.tangent (t R D i)=u • T.tangent τ) (b : K) :
    Weighted.at' T (dx (algebraMap K R b) v)=0 := by
  obtain ⟨u,rfl⟩ := decomp D hv
  rw [spread D,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Weighted.scale,map_sum,map_sum]
  obtain ⟨a,ha⟩ := h i
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
  obtain ⟨c,hc⟩ := h j
  exact Weighted.double T _ _ τ a c ha hc _
end Kernel

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## Reading linear relations among coordinates on analytic simplices -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleSheet AlgebraicBundleCompare AlgebraicBundleGM AlgebraicBundleLine
open AlgebraicBundleTransport AlgebraicBundleRelative AlgebraicBundleStokes Weighted
open Filter MeasureTheory SharpLN.LN Cycles.Chains
open scoped Topology AffineRings
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
    {m n : ℕ} (D : Coframe.Coordinates ℂ K (Fin m)) (E : Emb R) {U : Set (Pt R)}
namespace Kernel
variable (z : Extension.test (E := E) (U := U) n)
abbrev sample := (Extension.pure E U).take z
theorem tangent (a b : R) (h : ∀x∈U,x a = x b) :
    (sample E z).tangent a = (sample E z).tangent b := by
  have e : E.value a ∘ z.map =ᶠ[𝓝 z.point] E.value b ∘ z.map := by
    filter_upwards [z.enters] with t ht
    obtain ⟨x,hx,he⟩ := ht
    change E.store x = z.map t at he
    rw [Function.comp_apply,Function.comp_apply,← he,E.value_store,E.value_store,h x hx]
  funext j
  change fderiv ℝ (E.value a ∘ z.map) z.point _ = fderiv ℝ (E.value b ∘ z.map) z.point _
  rw [e.fderiv_eq]
theorem constant (a : R) (b : ℂ) (h : ∀x∈U,x a=b) : (sample E z).tangent a=0 := by
  rw [tangent E z a (algebraMap ℂ R b) (fun x hx => (h x hx).trans (x.commutes _).symm),(sample E z).base]

def Aligned (τ : R) (U : Set (Pt R)) :=
  ∀i,∃a b : ℂ, ∀x∈U,x (t R D i) = a+b*x τ
omit [IsScalarTower ℂ K R] in
theorem proportional {τ : R} (h : Aligned D τ U) (i) :
    ∃ c : ℂ,(sample E z).tangent (t R D i)=c • (sample E z).tangent τ := by
  obtain ⟨a,b,he⟩ := h i
  let T := sample E z
  refine ⟨T.point (algebraMap ℂ R b),?_⟩
  have hh (x : Pt R) (hx : x∈U) : x (t R D i) = x (algebraMap ℂ R a + algebraMap ℂ R b * τ) := by
    rw [map_add,map_mul,x.commutes,x.commutes,he x hx];rfl
  rw [tangent E z _ _ hh]
  change T.tangent _ = _
  rw [T.add,T.mul,T.base,T.base,smul_zero,add_zero,zero_add]

theorem null {τ : R} (h : Aligned D τ U) {v : Ω R} (hv : Vanishes K R v) (b : K) :
    (Extension.pure E U).send.f (dx (algebraMap K R b) v)=0 :=
  Extension.null _ _ (fun _ y => double D (sample E y) hv τ (proportional D E y h) b)
end Kernel

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## For almost every point on a tame simplex, equality at a fixed level persists locally -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleSheet AlgebraicBundleCompare AlgebraicBundleGM AlgebraicBundleLine
open AlgebraicBundleTransport AlgebraicBundleRelative AlgebraicBundleStokes Weighted
open Filter MeasureTheory SharpLN.LN Cycles.Chains
open scoped Topology AffineRings
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
    {m n : ℕ} (D : Coframe.Coordinates ℂ K (Fin m)) (E : Emb R) {U : Set (Pt R)}
open Stokes.Description
namespace Level
theorem preimage {g : RealSpace n → RealSpace m} {S : Set (RealSpace n)} {P : RealSpace m → Prop}
    (h : Described (· ∈ Cycles.mapGraph S g)) (hp : Described P) :
    Described (fun x => x∈S ∧ P (g x)) := by
  have he : Described (fun x => ∃ y,Fin.append x y∈Cycles.mapGraph S g ∧ P y) :=
    Described.ex (fun hc hu => (h.pull ((Tuple.copy hc).append hu)).both (hp.pull hu))
  apply he.of_iff
  intro x
  simp only [Cycles.mapGraph,mem_ofPred_eq,Boxes.initial_append,Boxes.suffix_append]
  aesop
theorem local' {A : RealSpace n → Prop} (h : Described A) : ∀ᵐ x∂volume,A x → ∀ᶠ y in 𝓝 x,A y := by
  obtain ⟨_,s,hs,_⟩ := h
  filter_upwards [Cycles.signs_local_ae s] with x hx he
  exact hx.mono fun y hy => (hs x y (fun p hp => (hy p hp).1)).mp he

variable (σ : simplex E U n)
abbrev μ (n : ℕ) := volume.restrict (Cycles.simplex n)
abbrev g := sample ((frame E).map.comp σ.val)
abbrev point := sample σ.val
theorem good : ∀ᵐ x∂μ n,ContDiffAt ℝ ⊤ (g E σ) x := by
  obtain ⟨_,hd⟩ := σ.prop.2
  filter_upwards [ae_restrict_of_ae (Cycles.analytic_ae hd),ae_restrict_mem (Cycles.compact_simplex n).isClosed.measurableSet]
    with x hx hm
  exact hx hm
theorem unchanged (a : R) (b : ℂ) :
    ∀ᵐ x∂μ n,point E σ x a=b → ∀ᶠ y in 𝓝 x,point E σ y a=b := by
  have hg (x) : E.value a (g E σ x) = point E σ x a := E.value_store _ _
  have hc := (E.polynomial a).eqv (AffineRings.CPoly.const b)
  have he := local' (preimage (show Described (· ∈ Cycles.mapGraph _ (g E σ)) from σ.prop.2) hc)
  filter_upwards [ae_restrict_of_ae he,ae_restrict_mem (Cycles.compact_simplex n).isClosed.measurableSet] with x hx hm hu
  exact (hx ⟨hm,(hg x).trans hu⟩).mono fun y hy => (hg y).symm.trans hy.2
end Level

end SharpPeriods.AlgebraicBundleTruncation


end

/-! ## Readings of horizontal factors have no mass on individual fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTruncation

open AlgebraicBundleSheet AlgebraicBundleCompare AlgebraicBundleGM AlgebraicBundleLine
open AlgebraicBundleTransport AlgebraicBundleRelative AlgebraicBundleStokes Weighted
open Filter MeasureTheory SharpLN.LN Cycles.Chains
open scoped Topology AffineRings
variable {K R : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
    {m n : ℕ} (D : Coframe.Coordinates ℂ K (Fin m)) (E : Emb R) {U : Set (Pt R)}
namespace Level
variable (σ : simplex E U n) (v : Ω R)
def density := Cycles.density (g E σ) (Integral.field (readAlg E U) (v n))
theorem integrable : Integrable (density E σ v) (μ n) := Integral.integrable _ _ Subset.rfl _ σ
theorem eqn : (Extension.pure E U).send.f v n σ = ∫x,density E σ v x ∂μ n := rfl
def test {x} (hx : ContDiffAt ℝ ⊤ (g E σ) x) : Extension.test (E := E) (U := U) n :=
  ⟨g E σ,x,hx,Eventually.of_forall (fun y => ⟨_,σ.prop.1 (asDelta y),rfl⟩)⟩
theorem valid {x} (hx : ContDiffAt ℝ ⊤ (g E σ) x) :
    density E σ v x = Weighted.at' (Kernel.sample E (test E σ hx)) v :=
  (Integral.good (readAlg E U) _).value (test E σ hx)

theorem multiply (a : R) : density E σ (a • v) =ᵐ[μ n] (fun x => point E σ x a * density E σ v x) := by
  filter_upwards [good E σ] with x hx
  rw [valid E σ _ hx,valid E σ _ hx,Weighted.scale]
  congr 1
  exact ((readAlg E U).point_apply _ _ _).trans (E.value_store _ _)
theorem atom {τ : R} (ht : Kernel.Aligned D τ U) (hv : Kernel.Vanishes K R v) (b : ℂ) :
    ∀ᵐx∂μ n,point E σ x τ=b → density E σ v x=0 := by
  filter_upwards [good E σ,unchanged E σ τ b] with x hx he hu
  rw [valid E σ _ hx]
  let z := test E σ hx
  have ht' : (Kernel.sample E z).tangent τ=0 := by
    have hh : E.value τ ∘ g E σ =ᶠ[𝓝 x] fun _ => b :=
      (he hu).mono fun y hy => (E.value_store _ _).trans hy
    funext j
    change fderiv ℝ (E.value τ ∘ g E σ) x _ = 0
    rw [hh.fderiv_eq];simp
  apply Kernel.zero D _ hv
  intro i
  obtain ⟨u,hq⟩ := Kernel.proportional D E z ht i
  rw [ht',smul_zero] at hq
  exact hq
end Level

end SharpPeriods.AlgebraicBundleTruncation
