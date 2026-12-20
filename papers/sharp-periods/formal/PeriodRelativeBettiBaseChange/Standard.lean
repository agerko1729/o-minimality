module

public import PeriodRelativeBettiBaseChange.Limits

@[expose] public section

/-!
# The specialization of a valuation-ring valued point as an ultrafilter limit
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Filter Topology Set
open scoped Topology Classical AffineRings
namespace Ultra
variable {ι : Type} (U : Ultrafilter ι)

abbrev Rep (z : V U) := (show Bounded U z.val from z.2).choose
abbrev output (z : V U) := (show Bounded U z.val from z.2).choose_spec.choose

theorem represents (z : V U) : cls U (Rep U z) = z.val :=
  (show Bounded U z.val from z.2).choose_spec.choose_spec.1
theorem limit (z : V U) : Tendsto (Rep U z) U (𝓝 (output U z)) :=
  (show Bounded U z.val from z.2).choose_spec.choose_spec.2

theorem converges (z : V U) (v : ι → ℂ) (hv : cls U v = z.val) :
    Tendsto v U (𝓝 (output U z)) :=
  (limit U z).congr' (Germ.coe_eq.mp ((represents U z).trans hv.symm))

def standard : V U →ₐ[ℂ] ℂ where
  toFun := output U
  map_one' := tendsto_nhds_unique (converges U 1 _ rfl) tendsto_const_nhds
  map_zero' := tendsto_nhds_unique (converges U 0 _ rfl) tendsto_const_nhds
  map_add' x y := by
    have h : cls U (Rep U x + Rep U y) = (x+y).val := by rw [map_add,represents,represents]; rfl
    exact tendsto_nhds_unique (converges U _ _ h) ((limit U x).add (limit U y))
  map_mul' x y := by
    have h : cls U (Rep U x * Rep U y) = (x*y).val := by rw [map_mul,represents,represents]; rfl
    exact tendsto_nhds_unique (converges U _ _ h) ((limit U x).mul (limit U y))
  commutes' x := tendsto_nhds_unique (converges U _ (fun _ => x) rfl) tendsto_const_nhds

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem evaluate (f : A →ₐ[ℂ] V U) (v : ι → A →ₐ[ℂ] ℂ) (h : sample U v = (inc U).comp f) :
    Tendsto v U (𝓝 ((standard U).comp f)) := by
  have H : IsInducing (fun u : A →ₐ[ℂ] ℂ => (u : A → ℂ)) := ⟨rfl⟩
  exact H.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr fun a => converges U (f a) _ (DFunLike.congr_fun h a))

theorem evaluates (v : ι → A →ₐ[ℂ] ℂ) {y} (h : Tendsto v U (𝓝 y)) :
    (standard U).comp (lift U (sample U v) (bounds U v h)) = y := by
  have h' := evaluate U (lift U (sample U v) (bounds U v h)) v rfl
  ext a
  exact tendsto_nhds_unique (((AffineRings.continuous_eval a).tendsto _).comp h')
    (((AffineRings.continuous_eval a).tendsto _).comp h)

end Ultra

end SharpPeriods.RelativeBetti.BaseChange
