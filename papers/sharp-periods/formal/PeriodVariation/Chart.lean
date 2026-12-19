module

public import PeriodVariation.Coordinates
public import PeriodGeometry.Fundamental

@[expose] public section

/-! # Semialgebraic coordinate neighborhoods of the complex base -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation

open Sheet

variable {K : Type} [CommRing K] [Algebra ℂ K] {l : ℕ} (B : Affine K) (t : Fin l → K)

structure Chart where
  region : Set B.Ambient
  domain : Set (Space l)
  point : Space l → B.Ambient
  origin : 0 ∈ domain
  isOpen : IsOpen domain
  stable : ∀ i, Horizontal.Stable i domain
  described : Described (· ∈ region)
  locus : region ⊆ B.locus ⊥
  continuous : ContinuousOn point domain
  analytic : ∀ c, AnalyticOnNhd ℂ (B.value c ∘ point) domain
  into : MapsTo point domain region
  onto : MapsTo (position B t) region domain
  left : ∀ x ∈ domain, position B t (point x) = x
  right : ∀ s ∈ region, point (position B t s) = s

namespace Chart

variable {B t} (Q : Chart B t) (x : Space l) (i : Fin l)

def cut := {s ∈ Q.region | ∀ j : {j // j ≠ i}, B.value (t j) s = x j}

theorem cut_subset : Q.cut x i ⊆ Q.region := fun _ hs => hs.1

theorem cut_described : Described (· ∈ Q.cut x i) :=
  Q.described.both (Described.all fun j : {j // j ≠ i} => (B.polynomial (t j)).eqv (CPoly.const (x j)))

theorem cut_column : column B (Q.cut x i) t i :=
  fun j hj _ hs _ ht => (hs.2 ⟨j,hj⟩).trans (ht.2 ⟨j,hj⟩).symm

variable {x} (hx : x ∈ Q.domain)

def path : Path (Q.point (Horizontal.ray i x 0)) (Q.point x) where
  toFun u := Q.point (Horizontal.ray i x (u.val:ℂ))
  continuous_toFun :=
    Q.continuous.comp_continuous (Horizontal.ray_continuous i |>.comp (continuous_const.prodMk continuous_subtype_val))
      (fun u : unitInterval => Q.stable i x hx u.val u.property)
  source' := by simp
  target' := by simp

theorem path_mem (s : unitInterval) : Q.path i hx s ∈ Q.cut x i := by
  have h := Q.stable i x hx s.val s.2
  refine ⟨Q.into h,fun j => ?_⟩
  exact (congrFun (Q.left _ h) j).trans (Horizontal.ray_off i x _ j.2)

end Chart

end SharpPeriods.Variation


end

/-! # Holomorphic flatness of the evaluated connection -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Chart

open Sheet Horizontal

variable {K : Type} [CommRing K] [Algebra ℂ K] {l r : ℕ} {B : Affine K} {t : Fin l → K}
    {d : Fin l → Derivation ℂ K K} (Q : Chart B t) (hc : Coordinates t d)
    {x : Space l} (hx : x ∈ Q.domain) (i : Fin l)

def character := B.point (Q.locus (Q.into hx))

abbrev val (b : K) := B.value b ∘ Q.point

theorem val_eq (b : K) : Q.val b x = Q.character hx b := (B.point_value _ b).symm

include hc hx in
theorem differential (b : K) : direction i (Q.val b) x = Q.val (d i b) x := by
  let v (a : K) := direction i (Q.val a) x
  have hp := Q.isOpen.mem_nhds hx
  have hz (j : Fin l) : v (t j) = (Pi.single i 1 : Space l) j := by
    have he : Q.val (t j) =ᶠ[𝓝 x] (fun y : Space l => y j) := by
      filter_upwards [hp] with y hy
      exact congrFun (Q.left _ hy) j
    rw [show v _ = _ from direction_congr he i]
    exact congrArg (fun F : Space l →L[ℂ] ℂ => F (Pi.single i 1))
      (ContinuousLinearMap.proj j : Space l →L[ℂ] ℂ).hasFDerivAt.fderiv
  have h : v b = Q.character hx (d i b) * v (t i) := by
    refine hc.tangent (Q.character hx) v ?_ ?_ ?_ i (fun j hj => by simp [hz,hj]) b
    · intro c
      have he : Q.val (algebraMap ℂ K c) =ᶠ[𝓝 x] (fun _ => c) := by
        filter_upwards [hp] with y hy
        rw [Q.val_eq hy,AlgHom.commutes]
        rfl
      rw [show v _ = _ from direction_congr he i]
      simp [Horizontal.direction]
    · intro a b
      have he : Q.val (a+b) =ᶠ[𝓝 x] (fun y => Q.val a y + Q.val b y) := by
        filter_upwards [hp] with y hy
        simp only [Q.val_eq hy,map_add]
      rw [show v _ = _ from direction_congr he i]
      exact direction_eq_of_slice ((Q.analytic a x hx).add (Q.analytic b x hx)).differentiableAt i
        ((slice_deriv (Q.analytic a x hx).differentiableAt i).add (slice_deriv (Q.analytic b x hx).differentiableAt i))
    · intro a b
      have he : Q.val (a*b) =ᶠ[𝓝 x] (fun y => Q.val a y * Q.val b y) := by
        filter_upwards [hp] with y hy
        simp only [Q.val_eq hy,map_mul]
      rw [show v _ = _ from direction_congr he i,
        direction_mul (Q.analytic a x hx).differentiableAt (Q.analytic b x hx).differentiableAt]
      change v a * Q.val b x + Q.val a x * v b = _
      rw [Q.val_eq hx,Q.val_eq hx]
      ring
  simpa only [hz,Pi.single_eq_same,mul_one,← Q.val_eq hx] using h

variable (M : Fin l → Fin r → Fin r → K)

def coefficients (i : Fin l) (x : Space l) : Exponential.Mat r := fun a b => Q.val (M i a b) x

include hc in
theorem connected (h : curvature d M) : Horizontal.Connection (Q.coefficients M) Q.domain where
  isOpen := Q.isOpen
  stable := Q.stable
  origin := Q.origin
  analytic j a b := Q.analytic (M j a b)
  flat x hx i j := by
    ext a b
    change direction i (Q.val (M j a b)) x + ∑ c,Q.val (M j a c) x * Q.val (M i c b) x =
      direction j (Q.val (M i a b)) x + ∑ c,Q.val (M i a c) x * Q.val (M j c b) x
    simp only [Q.differential hc hx,Q.val_eq hx]
    simpa only [map_add,map_sum,map_mul] using congrArg (Q.character hx) (h i j a b)

end SharpPeriods.Variation.Chart
