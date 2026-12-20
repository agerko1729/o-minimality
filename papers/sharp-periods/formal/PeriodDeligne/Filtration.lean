module

public import PeriodAlgebraicBundleDiagram.Grade

@[expose] public section

/-! # A decreasing filtration of graded cochains -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
variable {C D : System} {P : Grade C} {Q : Grade D}

/-- A filtration compatible with the differential and degree projections. -/
structure Filtration (P : Grade C) where
  sub : ℤ → Submodule ℂ C.E
  down : Antitone sub
  diff : ∀ j, sub j ≤ (sub j).comap C.d
  part : ∀ k j, sub j ≤ (sub j).comap (P.part k)

namespace Filtration
variable (F : Filtration P)
def Strict := ∀ j k x, P.part k x = x → C.d x ∈ F.sub j → ∃ y∈F.sub j,C.d y=C.d x
/-- The image of the cohomology of the filtered subcomplex in degree k. -/
def «on» (k:ℕ) (j:ℤ) : Submodule ℂ (P.H k) :=
  ((F.sub j).comap C.Z.subtype).map ((P.at' k).comp C.cls)
theorem mem (k:ℕ) (j:ℤ) (v:P.H k) :
    v∈F.on k j ↔ ∃z:C.Z,P.part k z.val=z.val ∧ z.val∈F.sub j ∧ C.cls z=v.val := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨P.z k z,P.idem k _,F.part k j hz,(P.cls k z).symm⟩
  rintro ⟨z,_,hz,he⟩
  exact ⟨z,hz,(congrArg (P.at' k) he).trans (P.fixes k v)⟩
theorem mono (k:ℕ) : Antitone (F.on k) :=
  fun _ _ h=>Submodule.map_mono (Submodule.comap_mono (F.down h))
def Bounded (k:ℕ) := (∃a,F.on k a=⊤) ∧ (∃a,F.on k a=⊥)
def Respects (G:Filtration Q) (p:Map C D) := ∀j,F.sub j ≤ (G.sub j).comap p.f
theorem respects {G:Filtration Q} {p:Map C D} (hp:P.Preserves Q p) (h:F.Respects G p) (k:ℕ) (j:ℤ) :
    F.on k j ≤ (G.on k j).comap (hp.map k) := by
  intro v hv
  obtain ⟨z,hz,he,hh⟩ := (F.mem k j v).mp hv
  refine (G.mem k j _).mpr ⟨p.z z,?_,h j he,?_⟩
  · exact (hp k _).trans (congrArg p.f hz)
  exact (p.cls z).symm.trans (congrArg p.h hh)
end Filtration

end SharpPeriods.Deligne
