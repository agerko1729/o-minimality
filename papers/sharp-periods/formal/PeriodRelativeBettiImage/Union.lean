module

public import PeriodRelativeBettiImage.Germs
public import PeriodRelativeBettiImage.Ambient
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

@[expose] public section

/-!
# Binary unions for singular cochains and sheaf sections
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory TopCat.Presheaf TopologicalSpace Opposite Cycles.Chains
open scoped Classical

variable {X : TopCat.{0}} {U V W : Opens X}

theorem cut_cut (F : Psh X) (h : U ≤ V) (g : V ≤ W) (a : sectionAt F W) :
    cut F h (cut F g a) = cut F (h.trans g) a :=
  (ConcreteCategory.congr_hom (F.map_comp (homOfLE g).op (homOfLE h).op) a).symm

theorem cut_refl (F : Psh X) (a : sectionAt F U) : cut F le_rfl a = a :=
  ConcreteCategory.congr_hom (F.map_id (op U)) a

def matchOn (F : Psh X) (a : sectionAt F U) (b : sectionAt F V) : Prop :=
  cut F (inf_le_left : U ⊓ V ≤ U) a = cut F inf_le_right b

theorem match_below (F : Psh X) {a : sectionAt F U} {b : sectionAt F V}
    (h : matchOn F a b) (f : W ≤ U) (g : W ≤ V) : cut F f a = cut F g b := by
  let k := le_inf f g
  exact (cut_cut F k inf_le_left a).symm.trans ((congrArg (cut F k) h).trans (cut_cut F k inf_le_right b))

theorem sheaf_glue (F : Sh X) (a : sectionAt F.presheaf U) (b : sectionAt F.presheaf V)
    (h : matchOn F.presheaf a b) : ∃ c : sectionAt F.presheaf (U ⊔ V),
      cut F.presheaf le_sup_left c = a ∧ cut F.presheaf le_sup_right c = b := by
  let T : Bool → Opens X := Bool.rec U V
  let f : ∀ j, T j ⟶ U ⊔ V := Bool.rec (homOfLE le_sup_left) (homOfLE le_sup_right)
  let t : ∀ j, sectionAt F.presheaf (T j) := Bool.rec a b
  have hh : U ⊔ V ≤ iSup T := sup_le (le_iSup T false) (le_iSup T true)
  have hm : F.presheaf.IsCompatible T t := by
    rintro (_|_) (_|_)
    · rfl
    · exact h
    · exact (match_below _ h inf_le_right inf_le_left).symm
    · rfl
  obtain ⟨c,hc,_⟩ := F.existsUnique_gluing' T (U ⊔ V) f hh t hm
  exact ⟨c,hc false,hc true⟩

theorem sheaf_eq (F : Sh X) (h : U ⊔ V = W) (a b : sectionAt F.presheaf W)
    (hu : cut F.presheaf (le_sup_left.trans h.le) a = cut F.presheaf (le_sup_left.trans h.le) b)
    (hv : cut F.presheaf (le_sup_right.trans h.le) a = cut F.presheaf (le_sup_right.trans h.le) b) :
    a = b := by
  refine section_ext F W _ _ fun x hx => ?_
  rcases show x ∈ U ∨ x ∈ V from h.ge hx with hx | hx
  · exact F.presheaf.germ_ext U hx _ _ hu
  · exact F.presheaf.germ_ext V hx _ _ hv

/-- Gluing before sheafification is still possible. Values of
simplices crossing both boundaries may be assigned arbitrarily. -/
theorem raw_glue (Z : Set X) (n : ℕ) (a : co Z U n) (b : co Z V n)
    (h : matchOn ((pre Z).X n) a b) : ∃ c : co Z (U ⊔ V) n,
      res Z le_sup_left n c = a ∧ res Z le_sup_right n c = b := by
  let s (σ : Simp X n) := if σ ∈ within (U : Set X) n then read Z a σ else read Z b σ
  have hz (σ) (hσ : σ ∈ within Z n) : s σ = 0 := by
    simp only [s,read_relative Z a hσ,read_relative Z b hσ,ite_self]
  obtain ⟨c,hc⟩ := build Z s hz (U ⊔ V)
  refine ⟨c,value_ext Z (fun σ => ?_),value_ext Z (fun σ => ?_)⟩
  · rw [← read_ambient,← read_ambient,read_res Z _ _ (lies σ),hc _ (fun t => Or.inl (lies σ t))]
    exact ite_eq_left (lies σ)
  · rw [← read_ambient,← read_ambient,read_res Z _ _ (lies σ),hc _ (fun t => Or.inr (lies σ t))]
    unfold s
    split
    · rename_i hu
      exact (agree Z inf_le_left inf_le_right _ _).mp h _ (fun t => ⟨hu t,lies σ t⟩)
    · rfl

end SharpPeriods.RelativeBetti.Image
