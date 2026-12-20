module

public import PeriodSmoothCover.Jets

@[expose] public section

/-!
# Vanishing in a Euclidean coordinate germ is algebraic vanishing near the point
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}
namespace Germ
variable (G : Germ A n)

theorem all_jets (k : ℕ) (a : A) (ha : a ∈ G.axes^k) : G.Jet k a := by
  induction k generalizing a with
  | zero => exact G.first a
  | succ k ih =>
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ (fun _ _ h k => h.add k)
    intro x hx y hy
    change x ∈ Submodule.span A (range G.t) at hx
    revert y
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact fun y hy => (ih y hy).axis i
    | zero =>
      intro y _
      rw [zero_mul]
      exact G.zero _
    | add x z _ _ h₁ h₂ =>
      intro y hy
      rw [add_mul]
      exact (h₁ y hy).add (h₂ y hy)
    | smul c x _ h =>
      intro y hy
      rw [smul_eq_mul,mul_comm c,mul_assoc]
      exact h (c*y) (Ideal.mul_mem_left _ _ hy)

theorem raise {k : ℕ} {a : A} (ha : a ∈ G.axes^k) (he : ∀ᶠ x in 𝓝 0, G.point x a = 0) :
    a ∈ G.ideal^(k+1) := by
  obtain ⟨p,hp,eq⟩ := G.all_jets k a ha
  have e : p = 0 := by
    apply MvPolynomial.funext; intro v
    rw [map_zero]
    apply tendsto_nhds_unique (eq v)
    apply tendsto_const_nhds.congr'
    filter_upwards [(line v).eventually he] with z hz
    simp [hz]
  simpa [e] using hp

instance : G.ideal.IsPrime := RingHom.ker_isPrime _
abbrev stalk := Localization.AtPrime G.ideal

theorem vanish [IsNoetherianRing A] (h : G.read.toRingHom.Etale)
    {a : A} (he : ∀ᶠ x in 𝓝 0, G.point x a = 0) : ∃ b : A, G.point 0 b ≠ 0 ∧ b*a = 0 := by
  let f := algebraMap A G.stalk
  let m := IsLocalRing.maximalIdeal G.stalk
  have ht : G.axes.map f = m := by
    have e := AlgebraicBundleFree.extended (S := G.stalk) G.read.toRingHom h G.ideal
    rw [show G.ideal.comap G.read.toRingHom = RingHom.ker ((G.point 0).comp G.read) from rfl,
      AlgebraicBundleFree.at_zero _ (by simpa [read] using G.at_zero),← Ideal.map_map] at e
    simpa [axes,Ideal.map_span,← range_comp,comp_def,read,f,m] using e
  have hh (k : ℕ) : f a ∈ m^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ht,← Ideal.map_pow] at ih
      obtain ⟨b,hb,hba⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff G.ideal.primeCompl G.stalk _ _).mp ih
      have hp := G.raise hba (he.mono (fun x hx => by rw [map_mul,hx,mul_zero]))
      change f a ∈ (IsLocalRing.maximalIdeal _)^_
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal G.ideal G.stalk,← Ideal.map_pow]
      exact (IsLocalization.algebraMap_mem_map_algebraMap_iff G.ideal.primeCompl G.stalk _ _).mpr ⟨b,hb,hp⟩
  have e : f a ∈ ⨅ k : ℕ, m^k := (Submodule.mem_iInf _).mpr hh
  rw [m.iInf_pow_eq_bot_of_isLocalRing (IsLocalRing.maximalIdeal.isMaximal G.stalk).ne_top,
    Submodule.mem_bot] at e
  obtain ⟨b,hb⟩ := (IsLocalization.map_eq_zero_iff G.ideal.primeCompl G.stalk a).mp e
  exact ⟨b,b.property,hb⟩

end Germ

end SharpPeriods.SmoothCover
