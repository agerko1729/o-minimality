module

public import PeriodRelativeBettiLocalSystem.Complex

@[expose] public section

/-!
# Local bases simultaneously preserve the integral lattice in every degree
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set Filter unitInterval
open scoped Classical Topology

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)
  (hB : Local.Stable F) (hS : Contracts S)

include hB hS in
theorem along (k : ℕ) (U : Opens S) (s : flat F k U) {x y : S} (γ : Path x y)
    (hγ : ∀ i, γ i ∈ U) :
    s.val y ∈ lattice (F.pair y) k ↔ s.val x ∈ lattice (F.pair x) k := by
  let f (t : I) := s.val (γ t) ∈ lattice (F.pair (γ t)) k
  have h : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
    have hh := Local.parallel F k hB hS.joins (γ t) s.val (s.2.1 _ (hγ t))
    filter_upwards [(γ.continuous.tendsto t).eventually hh] with a ha
    exact propext ha
  have he := h.apply_eq_of_preconnectedSpace 1 0
  unfold f at he
  rw [γ.target,γ.source] at he
  exact he.to_iff

/-- The same tube gives coordinates for both fields in all degrees.
On the inner neighborhood they preserve the integral lattices. -/
structure Chart (x : S) where
  U : Opens S
  W : Opens S
  atCenter : x ∈ W
  incl : W ≤ U
  all : AllPoints F U
  integers : ∀ k (s : flat F k U) y, y ∈ W →
    (s.val y ∈ lattice (F.pair y) k ↔ s.val x ∈ lattice (F.pair x) k)

include hB hS in
theorem charts (x : S) (A : Set S) (hA : A ∈ 𝓝 x) : ∃ c : Chart F x, (c.U : Set S) ⊆ A := by
  obtain ⟨U,hx,hU,hu⟩ := all_bijections F hB hS x A hA
  have hm := U.2.mem_nhds hx
  obtain ⟨W,hW,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem hm (hS.joins x U hm))
  refine ⟨⟨U,⟨W,ho⟩,hx',fun _ hy => (hW hy).1,hu,fun k s y hy => ?_⟩,hU⟩
  obtain ⟨γ,hγ⟩ := (hW hy).2
  exact along F hB hS k U s γ hγ

namespace Chart

variable {F} {x : S} (c : Chart F x) (k : ℕ) (ht : (F.rule k).System)
    {O : Opens S} (h : O ≤ c.W)

abbrev coeff := cohom ℚ (F.tube c.U) k
abbrev coeffC := Cohomology (F.tube c.U) k

def integersAt : Set (c.coeffC k) :=
  {v | (F.restrictTo k c.U v).val x ∈ lattice (F.pair x) k}

theorem integer_iff (s : flat F k O) (y : O) :
    s.val y.val ∈ lattice (F.pair y.val) k ↔
      trivializeC F k (h.trans c.incl) c.all ht s y ∈ integersAt c k := by
  let v := trivializeC F k (h.trans c.incl) c.all ht s y
  have hv := c.integers k (F.restrictTo k c.U v) y.val (h y.2)
  have he : (F.restrictTo k c.U v).val y.val = s.val y.val :=
    read_valueC F k (h.trans c.incl) c.all s y
  rw [he] at hv
  exact hv

theorem finite (hf : F.IntegralFinite k) : FiniteDimensional ℚ (c.coeff k) := by
  let _ := hf x
  let _ := Scalar.rational_finite (F.pair x) k
  let e := (Scalar.identify ℚ (F.pair x) k).trans
    (LinearEquiv.ofInjective _ (Scalar.injective (F.pair x) k))
  exact (e.trans (coordinate F k c.all x (c.incl c.atCenter)).symm).finiteDimensional

end Chart

end SharpPeriods.RelativeBetti.LocalSystem
