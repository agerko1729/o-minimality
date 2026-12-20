module

public import PeriodRelativeBettiGeometric.Pattern

@[expose] public section

/-!
# Simultaneous generic choice on every subset of the Zariski space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry
open scoped Classical Schemes AffineRings

variable {Z : Type} [TopologicalSpace Z]

def Selectable (P : Set Z → Prop) :=
  ∀ W : Set Z, W.Nonempty → ∃ U, IsOpen U ∧ (U ∩ W).Nonempty ∧ ∀ V, V ⊆ U ∩ W → P V

namespace Selectable

variable {P Q : Set Z → Prop}

theorem mono (h : Selectable P) (hh : ∀ V, P V → Q V) : Selectable Q := by
  intro W hW
  obtain ⟨U,hU,hu,h⟩ := h W hW
  exact ⟨U,hU,hu,fun V hV => hh V (h V hV)⟩

theorem both (h : Selectable P) (k : Selectable Q) : Selectable (fun U => P U ∧ Q U) := by
  intro W hW
  obtain ⟨U,hU,hu,h⟩ := h W hW
  obtain ⟨T,hT,ht,k⟩ := k _ hu
  refine ⟨T ∩ U,hT.inter hU,by rwa [inter_assoc],fun V hV => ?_⟩
  rw [inter_assoc] at hV
  exact ⟨h V (hV.trans inter_subset_right),k V hV⟩

theorem many {ι : Type*} {P : ι → Set Z → Prop} (s : Finset ι) (h : ∀ i ∈ s, Selectable (P i)) :
    Selectable (fun U => ∀ i ∈ s, P i U) := by
  induction s using Finset.induction_on with
  | empty => exact fun W hW => ⟨univ,isOpen_univ,by simpa using hW,by simp⟩
  | insert i s _ ih =>
    simpa only [Finset.forall_mem_insert] using
      (h i (Finset.mem_insert_self _ _)).both (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

def Uniform (T U : Set Z) := ∀ x ∈ U, ∀ y ∈ U, x ∈ T ↔ y ∈ T

theorem opened {T : Set Z} (h : IsOpen T) : Selectable (Uniform T) := by
  intro W hW
  by_cases ht : (T ∩ W).Nonempty
  · exact ⟨T,h,ht,fun _ e _ hx _ hy => iff_of_true (e hx).1 (e hy).1⟩
  exact ⟨univ,isOpen_univ,by simpa using hW,fun _ e x hx y hy =>
    iff_of_false (fun he => ht ⟨x,he,(e hx).2⟩) (fun he => ht ⟨y,he,(e hy).2⟩)⟩

end Selectable

variable {S : Schemes.Space} (D : Schemes.Chart S)

def basic (d : D.ring) : Set S.left := D.enter.left '' (PrimeSpectrum.basicOpen d : Set (PrimeSpectrum D.ring))

theorem basic_open (d : D.ring) : IsOpen (basic D d) :=
  D.enter.left.isOpenEmbedding.isOpenMap _ (PrimeSpectrum.basicOpen d).isOpen

theorem in_basic (d : D.ring) (x : Strata.Pt D.ring) :
    Schemes.origin (D.map x) ∈ basic D d ↔ x d ≠ 0 := by
  exact (D.enter.left.isOpenEmbedding.injective.mem_set_image).trans (not_congr (Strata.origin_test x d))

theorem select_pattern {P : Set S.left → Prop}
    (h : ∀ D : Schemes.Chart S, ∃ T, ∀ U, GoodPattern D T U → P U) : Selectable P := by
  rintro W ⟨x,hx⟩
  let D := Schemes.Chart.above x
  obtain ⟨T,hT⟩ := h D
  have hm := Selectable.many T (fun d _ => Selectable.opened (basic_open D d))
  obtain ⟨L,hL,hl,hu⟩ := hm (D.support ∩ W) ⟨x,Schemes.Chart.above_mem x,hx⟩
  refine ⟨L ∩ D.support,hL.inter D.support_open,by rwa [inter_assoc],fun V hV => ?_⟩
  rw [inter_assoc] at hV
  refine hT V ⟨fun _ e => (hV e).2.1,fun a b ha hb d hd => ?_⟩
  exact not_iff_not.mp ((in_basic D d a).symm.trans ((hu V hV d hd _ ha _ hb).trans (in_basic D d b)))

end SharpPeriods.RelativeBetti.Geometric
