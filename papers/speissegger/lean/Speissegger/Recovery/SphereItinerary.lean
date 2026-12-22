module

public import Speissegger.Recovery.SphereNeighborhood
public import Speissegger.Recovery.SphereAgreement
public import Speissegger.Intrinsic

@[expose] public section

/-!
# Ordered parametric transitions on the sphere

The input field is only required to be tangent and analytic in
local sphere coordinates. The statement includes stopped passages,
arbitrary ordered visits and cofinal neighborhoods of regular-ended
continuous paths. There is no condition on interior singularities.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {U V : A × Space → Space} {B : Set A} {a : A} {E F : Set (A × Pair)} {S : Set (A × Space)}
  {bs cs : List (Block A)} {γ : ℝ → Space} {x y z : Space}

theorem Localized.agree (h : Localized B U a γ) (he : Agree U V) : Localized B V a γ := by
  intro ε hε
  obtain ⟨δ,hδ,E,hE,D,cs,hne,hknown,hpar,hgood,⟨k,hk⟩,hgraph,hfirst,hmatch⟩ := h ε hε
  rw [graph_agree he] at hgraph
  refine ⟨δ,hδ,E,hE,D,cs,hne,hknown,hpar,fun b hb =>
    ⟨(hgood b hb).1,(hgood b hb).2.agree he⟩,
    ⟨k,fun b hb => (hk b hb).agree he⟩,hgraph,?_,hmatch⟩
  intro S hS
  rw [← firstGraph_agree he]
  exact hfirst S hS

theorem intrinsic_itinerary (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : Intrinsic B V) (ht : ∀ m ∈ B, Tangent (fun z => V (m,z)))
    (hpar : ∀ w ∈ E, w.1 ∈ B) (hE : Definable sourceAtoms E)
    (hbs : ∀ b ∈ bs, b.Named sourceAtoms) (hs : ∀ b ∈ bs, Suitable V E b) (hne : bs ≠ []) :
    (∃ n, ∀ b ∈ bs, Depth V E b n) ∧ Definable sourceAtoms (graph V E bs) ∧
      ∀ S, Definable sourceAtoms S → Definable sourceAtoms (firstGraph V E bs S) := by
  have he : Agree V (extend V) := fun a _ hp => (extend_eq V a hp).symm
  have hc := Analytic.compact_coverage (hB.prod globe_compact)
  have ht' := fun m hm => (ht m hm).agree (he m)
  have hs' := fun b hb => (hs b hb).agree he
  obtain ⟨n,hn⟩ := itinerary_depth hB hb ha.extended ht' hpar (fun b hk => (hbs b hk).ambient) hs'
  refine ⟨⟨n,fun b hb => (hn b hb).agree he.symm⟩,?_,fun S hS => ?_⟩
  · rw [graph_agree he]
    exact graph_definable hc hB hb ha.extended ht' hpar hE hbs hs' hne
  rw [firstGraph_agree he]
  exact firstGraph_definable hc hB hb ha.extended ht' hpar hE hbs hs' hne hS

omit [FiniteDimensional ℝ A] in
theorem intrinsic_unique (ha : Intrinsic B V) (hab : a ∈ B)
    (h : (a,x,y) ∈ firstGraph V E bs S) (k : (a,x,z) ∈ firstGraph V F cs S) : y = z := by
  have he : Agree V (extend V) := fun a _ hp => (extend_eq V a hp).symm
  rw [firstGraph_agree he] at h k
  have hx : AnalyticOnNhd ℝ (fun z => extend V (a,z)) globe := fun z hz =>
    (ha.extended (a,z) ⟨hab,hz⟩).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  exact firstGraph_unique hx h k

theorem intrinsic_localized (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : Intrinsic B V) (ht : ∀ m ∈ B, Tangent (fun z => V (m,z))) (hab : a ∈ B)
    (hγ : ContinuousOn γ (Icc 0 1)) (hxg : γ 0 ∈ globe) (hyg : γ 1 ∈ globe)
    (hx : V (a,γ 0) ≠ 0) (hy : V (a,γ 1) ≠ 0) : Localized B V a γ := by
  have he : Agree V (extend V) := fun a _ hp => (extend_eq V a hp).symm
  have hc := Analytic.compact_coverage (hB.prod globe_compact)
  have ht' := fun m hm => (ht m hm).agree (he m)
  have hx' : extend V (a,γ 0) ≠ 0 := by rwa [extend_eq V a hxg]
  have hy' : extend V (a,γ 1) ≠ 0 := by rwa [extend_eq V a hyg]
  exact (localized hc hB hb ha.extended ht' hab hγ hxg hyg hx' hy').agree he.symm

end Speissegger.Sphere.Itinerary
