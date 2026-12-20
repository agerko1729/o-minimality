module

public import PeriodDeligneSystems
public import PeriodFiniteHodge

@[expose] public section

/-!
# Path independence on constant graded pieces before polarizing
-/

noncomputable section

namespace SharpPeriods.ConstantGrades

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space Point)
open MixedComparison (V)
open DeligneStrata (Structure Variation)
open DeligneSystems (space lattice act lo hi At Layers Span Realized Admissible depth)
open DeligneLayers (Layer projection filtration)
open scoped Classical Schemes Topology ComplexOrder
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} (v : Variation M)
  {d l : ℕ} (j : Fin l) {x y z : Point S}



abbrev F (M : Structure P) (d : ℕ) (j : Fin l) (x : Point S) := filtration (lo M d l x j) (hi M d l x j) (M x).F
abbrev π (M : Structure P) (d : ℕ) (j : Fin l) (x : Point S) := projection (lo M d l x j) (hi M d l x j)
abbrev high (γ : Path x y) := RationalHodge.restrict (DeligneSystems.travel γ) (DeligneSystems.moves (d:=d) v γ j.succ)

theorem apply (γ : Path x y) (a : hi M d l x j) :
    act v γ j (π M d j x a)=π M d j y (high (d:=d) v j γ a) := rfl

theorem onto : Surjective (π M d j x) := Submodule.mkQ_surjective _

theorem join (γ : Path x y) (δ : Path y z) :
    act (d:=d) v (γ.trans δ) j=(act v γ j).trans (act v δ j) := by
  apply LinearEquiv.ext
  intro b
  obtain ⟨a,rfl⟩ := onto j b
  rw [LinearEquiv.trans_apply,apply,apply,apply]
  exact congrArg (π M d j z) (Subtype.ext (DFunLike.congr_fun (FiniteHodge.join P γ δ) a.val))

theorem undo (γ : Path x y) (a : space M d x j) : act v γ.symm j (act v γ j a)=a := by
  obtain ⟨b,rfl⟩ := onto j a
  rw [apply,apply]
  exact congrArg (π M d j x) (Subtype.ext (FiniteHodge.undo P γ b.val))

def Trivial (d : ℕ) := ∀ (x : Point S) (γ : Path x x) (a : space M d x j),act v γ j a=a
def Filtered (d : ℕ) := ∀ (x y : Point S) (γ : Path x y) p,(F M d j x p).map (act v γ j).toLinearMap≤F M d j y p

theorem same (u : Trivial v j d) (γ δ : Path x y) : act (d:=d) v γ j=act v δ j := by
  apply LinearEquiv.ext
  intro a
  apply (act (d:=d) v δ.symm j).injective
  rw [undo,←LinearEquiv.trans_apply,←join,u]

theorem match_step (t : Filtered v j d) (γ : Path x y) (p : ℤ) :
    (F M d j x p).map (act v γ j).toLinearMap=F M d j y p := by
  refine le_antisymm (t _ _ γ p) ?_
  intro a h
  obtain ⟨b,rfl⟩ := (act v γ j).surjective a
  have e := t _ _ γ.symm p ⟨_,h,rfl⟩
  change act v γ.symm j (act v γ j b)∈F M d j x p at e
  rw [undo] at e
  exact ⟨b,e,rfl⟩

end SharpPeriods.ConstantGrades
