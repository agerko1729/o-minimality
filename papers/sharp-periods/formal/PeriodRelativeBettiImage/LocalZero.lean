module

public import PeriodRelativeBettiImage.Assembly
public import PeriodRelativeBettiImage.Kernel

@[expose] public section

/-!
# The kernel of the section map is acyclic
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopologicalSpace Opposite Cycles.Chains

variable {X : TopCat.{0}} (Z : Set X) {U V : Opens X} {n : ℕ}

theorem vanishes_iff (h : V ≤ U) (a : co Z U n) :
    res Z h n a = 0 ↔ ∀ σ ∈ within (sub (V : Set X) U) n, value Z a σ = 0 := by
  constructor
  · intro he σ hσ
    have hx : ambient σ ∈ within (V : Set X) n := hσ
    rw [← read_ambient,← read_res Z h a hx,he,read,dite_eq_left hx]
    rfl
  · intro hv
    refine value_ext Z fun σ => ?_
    rw [res_value]
    exact hv _ (fun x => (σ x).property)

theorem small_kernel {I : Type} (B : I → Opens X) (h : ∀ i, B i ≤ U)
    (hh : ∀ x ∈ U, ∃ i, x ∈ B i) (a : co Z U (n+1))
    (ha : ∀ i, res Z (h i) (n+1) a = 0) (hd : d Z (n+1) (n+2) a = 0) :
    ∃ b : co Z U n, (∀ i, res Z (h i) n b = 0) ∧ d Z n (n+1) b = a := by
  let T : Covering I (sub Z U) :=
    ⟨fun i => sub (B i : Set X) U,fun i => (B i).2.preimage continuous_subtype_val,
      fun x => hh x.val x.2⟩
  have hz : supports (T.small (n+1)) ≤ (test Z a).ker := by
    refine fun _ hc => supported_ext (g := 0) ?_ hc
    rintro σ (⟨i,hi⟩|hi)
    · exact (vanishes_iff Z (h i) a).mp (ha i) σ hi
    · exact vanish Z a hi
  have ht (c : Chain U (n+2)) : test Z a (boundary U (n+1) c) = 0 := by
    rw [← d_test,hd]
    rfl
  obtain ⟨v,hv,eq⟩ := T.primitive (test Z a) hz ht
  obtain ⟨b,hb⟩ := test_surj Z v (fun _ hc => hv (fun _ hσ => Or.inr (hc hσ)))
  refine ⟨b,fun i => (vanishes_iff Z (h i) b).mpr (fun σ hσ => ?_),test_ext Z (LinearMap.ext fun c => ?_)⟩
  · rw [value,hb]
    exact hv (supported_atom (Or.inl ⟨i,hσ⟩))
  · rw [d_test,hb]
    exact LinearMap.congr_fun eq c

theorem local_primitive (a : co Z U (n+1)) (ha : toLocal (raw Z (n+1)) U a = 0)
    (hd : d Z (n+1) (n+2) a = 0) :
    ∃ b : co Z U n, toLocal (raw Z n) U b = 0 ∧ d Z n (n+1) b = a := by
  have hc (x : U) := (local_zero (raw Z (n+1)) a).mp ha _ x.2
  choose B hB h h₀ using hc
  obtain ⟨b,hb,he⟩ := small_kernel Z B h (fun x hx => ⟨⟨x,hx⟩,hB ⟨x,hx⟩⟩) a h₀ hd
  exact ⟨b,(local_zero (raw Z n) b).mpr (fun x hx => ⟨_,hB ⟨x,hx⟩,_,hb ⟨x,hx⟩⟩),he⟩

theorem local_injective (a : co Z U 0) (ha : toLocal (raw Z 0) U a = 0) : a = 0 := by
  refine value_ext Z fun σ => ?_
  let x := σ (.single 0)
  obtain ⟨V,hV,h,he⟩ := (local_zero (raw Z 0) a).mp ha x.val x.2
  exact (vanishes_iff Z h a).mp he σ (fun t => by rw [Subsingleton.elim t (.single 0)]; exact hV)

end SharpPeriods.RelativeBetti.Image
