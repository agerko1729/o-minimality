module

public import PeriodRelativeBettiImage.Refinement
public import PeriodRelativeBettiImage.Ambient

@[expose] public section

/-!
# Assembling a section of a singular cochain sheaf by ordered local choices
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set Filter CategoryTheory TopCat.Presheaf TopologicalSpace Opposite Cycles.Chains
open scoped Topology Classical

variable {X : TopCat.{0}} {Z : Set X} {n : ℕ} {U : Opens X}

abbrev raw (Z : Set X) (n : ℕ) := (pre Z).X n

variable {a : sectionAt (germs (raw Z n)) U} (p : ℕ → Patch a)

def assign (σ : Simp X n) : ℂ :=
  if h : ∃ i, σ ∈ within ((p i).W : Set X) n then read Z (p (Nat.find h)).b σ else 0

theorem assign_rel (σ : Simp X n) (h : σ ∈ within Z n) : assign p σ = 0 := by
  unfold assign
  split
  · exact read_relative Z _ h
  · rfl

/-- Near a point of patch i, only indices up to i can be
chosen. Their cochains agree locally whenever their shrunk
domains accumulate at the point. -/
theorem consistent {x : X} {i : ℕ} (hx : x ∈ (p i).W) :
    ∃ T : Opens X, x ∈ T ∧ T ≤ (p i).W ∧
      ∀ σ ∈ within (T : Set X) n, assign p σ = read Z (p i).b σ := by
  have he (j : ℕ) : ∃ B ∈ 𝓝 x, ∀ σ ∈ within B n, σ ∈ within ((p j).W : Set X) n →
      read Z (p j).b σ = read Z (p i).b σ := by
    by_cases h : x ∈ closure ((p j).W : Set X)
    · obtain ⟨V,hv,f,g,eq⟩ := (p j).match_at (p i) ((p j).closed ⟨h,(p i).le ((p i).smaller hx)⟩) ((p i).smaller hx)
      exact ⟨V,V.2.mem_nhds hv,fun σ hσ _ => (agree Z f g _ _).mp eq σ hσ⟩
    · exact ⟨(closure ((p j).W : Set X))ᶜ,isClosed_closure.isOpen_compl.mem_nhds h,
        fun _ hσ hw => False.elim (hσ (.single 0) (subset_closure (hw (.single 0))))⟩
  choose B hB hc using he
  have hall : ∀ᶠ y in 𝓝 x, ∀ j ∈ Finset.Iic i, y ∈ B j :=
    (eventually_all_finset _).mpr fun j _ => hB j
  obtain ⟨t,ht,ho,hxt⟩ := mem_nhds_iff.mp (inter_mem ((p i).W.2.mem_nhds hx) hall)
  refine ⟨⟨t,ho⟩,hxt,fun _ h => (ht h).1,fun σ hσ => ?_⟩
  have hi : σ ∈ within ((p i).W : Set X) n := fun y => (ht (hσ y)).1
  have ha : ∃ j, σ ∈ within ((p j).W : Set X) n := ⟨i,hi⟩
  rw [assign,dite_eq_left ha]
  exact hc _ _ (fun y => (ht (hσ y)).2 _ (Finset.mem_Iic.mpr (Nat.find_min' ha hi))) (Nat.find_spec ha)

theorem assemble (hc : ∀ x ∈ U, ∃ i, x ∈ (p i).W) :
    ∃ b : co Z U n, toLocal (raw Z n) U b = a := by
  obtain ⟨b,hb⟩ := build Z (assign p) (assign_rel p) U
  refine ⟨b,section_ext ((resolved Z).X n) _ _ _ fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := hc x hx
  obtain ⟨T,hT,ht,he⟩ := consistent p hi
  let f := ht.trans (p i).smaller
  let g := f.trans (p i).le
  have ha := (agree Z g f b (p i).b).mpr (fun σ hσ =>
    (hb σ (fun y => g (hσ y))).trans (he σ hσ))
  exact ((same (raw Z n) _ _).mpr
    ((raw Z n).germ_ext T hT (homOfLE g) (homOfLE f) ha)).trans ((p i).germ (f hT))

end SharpPeriods.RelativeBetti.Image
