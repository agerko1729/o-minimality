module

public import PeriodRelativeBettiBaseChange.Ultra
public import PeriodAlgebraicPairs.Points

@[expose] public section

/-!
# Convergent affine characters and specialization through the valuation ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open Filter Topology Set
open scoped Topology Classical AffineRings
namespace Ultra
variable {ι A : Type} (U : Ultrafilter ι) [CommRing A] [Algebra ℂ A]

def lift (f : A →ₐ[ℂ] K U) (h : ∀ a, Bounded U (f a)) : A →ₐ[ℂ] V U where
  toRingHom := f.toRingHom.codRestrict (V U).toSubring h
  commutes' a := Subtype.ext (f.commutes a)

theorem cast_lift (f : A →ₐ[ℂ] K U) (h : ∀ a, Bounded U (f a)) :
    (inc U).comp (lift U f h) = f := rfl

theorem bounds (p : ι → A →ₐ[ℂ] ℂ) {x : A →ₐ[ℂ] ℂ} (h : Tendsto p U (𝓝 x)) (a : A) :
    Bounded U (sample U p a) :=
  ⟨_,_,rfl,((AffineRings.continuous_eval a).tendsto _).comp h⟩

theorem specializes (p : ι → A →ₐ[ℂ] ℂ) (h : ∀ a,Bounded U (sample U p a)) :
    ∃ x, Tendsto p U (𝓝 x) := by
  choose x hx using fun a => (bounded_iff U (fun i => p i a)).mp (h a)
  have const {a : A} {b : ℂ} (e : ∀ i, p i a = b) : x a = b :=
    tendsto_nhds_unique (hx a) (tendsto_const_nhds.congr fun i => (e i).symm)
  let f : A →ₐ[ℂ] ℂ := {
    toFun := x
    map_one' := const fun i => map_one (p i)
    map_zero' := const fun i => map_zero (p i)
    map_add' := fun a b => tendsto_nhds_unique (hx (a+b)) (((hx a).add (hx b)).congr fun i => (map_add (p i) a b).symm)
    map_mul' := fun a b => tendsto_nhds_unique (hx (a*b)) (((hx a).mul (hx b)).congr fun i => (map_mul (p i) a b).symm)
    commutes' := fun a => const fun i => (p i).commutes a }
  have H : IsInducing (fun u : A →ₐ[ℂ] ℂ => (u : A → ℂ)) := ⟨rfl⟩
  exact ⟨f,H.tendsto_nhds_iff.mpr (tendsto_pi_nhds.mpr hx)⟩

end Ultra

end SharpPeriods.RelativeBetti.BaseChange
