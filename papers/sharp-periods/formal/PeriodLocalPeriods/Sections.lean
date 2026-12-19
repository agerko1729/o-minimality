module

public import PeriodLocalPeriods.Comparison

@[expose] public section

/-!
# Gluing functionals on the images of affine charts
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

variable {S X Y : Space} (p : X ⟶ S) (f : Y ⟶ X) (k : ℕ)

abbrev Dual (s : Point S) := betti p f s k →ₗ[ℂ] ℂ
abbrev Values := ∀ s, Dual p f k s

structure Sections (I : Type) where
  patch : I → Patch S
  atlas : ∀ i, Atlas p f (patch i)
  sectionAt : ∀ i, (atlas i).Classes k

namespace Sections

variable [LocallyOfFiniteType S.hom] {p f k} {I : Type} (A : Sections p f k I)

def support := ⋃ i, range (A.patch i).base

omit [LocallyOfFiniteType S.hom] in
theorem supported (s : Point S) : s ∈ A.support ↔ ∃ i t, (A.patch i).base t = s := mem_iUnion

def read (i : I) (t : (A.patch i).parameter) : Dual p f k ((A.patch i).base t) :=
  (A.atlas i).value (A.sectionAt i) t

def Matches (L : Values p f k) := ∀ i t, L ((A.patch i).base t) = A.read i t

def Compatible := ∀ i j s t, (A.patch i).base s = (A.patch j).base t → HEq (A.read i s) (A.read j t)

theorem invariant {L : Values p f k} (h : A.Matches L) : A.Compatible := by
  intro i j s t he
  rw [← h i s,← h j t]
  exact congr_arg_heq L he

/-- The extension by zero off the union of the chart images
is never used in the period evaluation. -/
def values : Values p f k := by
  intro s
  by_cases h : s ∈ A.support
  · let j := ((A.supported s).mp h).choose
    let t := ((A.supported s).mp h).choose_spec.choose
    have he := ((A.supported s).mp h).choose_spec.choose_spec
    exact he ▸ A.read j t
  exact 0

theorem local_eq (h : A.Compatible) : A.Matches A.values := by
  intro i t
  have hs := (A.supported _).mpr ⟨i,t,rfl⟩
  unfold values
  rw [dite_eq_left hs]
  apply eq_of_heq
  refine (eqRec_heq _ _).trans ?_
  exact h _ _ _ _ ((A.supported _).mp hs).choose_spec.choose_spec

theorem compatible_iff : A.Compatible ↔ ∃ L, A.Matches L :=
  ⟨fun h => ⟨A.values,A.local_eq h⟩,fun ⟨_,h⟩ => A.invariant h⟩

theorem unique {L M : Values p f k} (hl : A.Matches L) (hm : A.Matches M) (s : Point S) (hs : s ∈ A.support) :
    L s = M s := by
  obtain ⟨i,t,rfl⟩ := (A.supported s).mp hs
  exact (hl i t).trans (hm i t).symm

end Sections
end SharpPeriods.LocalPeriods
