module

public import PeriodConstantGrades.Pairing

@[expose] public section

/-!
# A criterion on the actual Betti space for parallel graded polarizations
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



open DeligneSystems (travel)
def Loops (M : Structure P) (d : ℕ) (j : Fin l) :=
  ∀ (x : Point S) (γ : Path x x) a,a∈hi M d l x j → travel γ a-a∈lo M d l x j
def Paths (M : Structure P) (d : ℕ) (j : Fin l) :=
  ∀ (x y : Point S) (γ : Path x y) (p : ℤ) a,a∈(M x).F p → a∈hi M d l x j →
    travel γ a∈(M y).F p⊓hi M d l y j⊔lo M d l y j

theorem trivial (k : Loops M d j) : Trivial v j d := by
  intro x γ a
  obtain ⟨b,rfl⟩ := onto j a
  rw [apply]
  exact (Submodule.Quotient.eq _).mpr (k _ γ b.val b.prop)

theorem filtered (k : Paths M d j) : Filtered v j d := by
  rintro x y γ p _ ⟨_,⟨b,h,rfl⟩,rfl⟩
  obtain ⟨a,⟨s,m⟩,r,g,q⟩ := Submodule.mem_sup.mp (k _ _ γ p b.val h b.prop)
  let w : hi M d l y j := ⟨a,m⟩
  have n : π M d j y (high v j γ b)=π M d j y w := by
    apply (Submodule.Quotient.eq _).mpr
    change travel γ b.val-a∈lo M d l y j
    rwa [←q,add_sub_cancel_left]
  exact ⟨w,s,((apply v j γ b).trans n).symm⟩

theorem realize (s : Span M d l) (C : Layers M d l) (a : ∀ j : Fin l,Trivial v j d)
    (b : ∀ j : Fin l,Filtered v j d) : Realized M d l := by
  let L : Layers M d l := fun x j => layer v j (b j) (fun y => C y j) x
  have p : DeligneSystems.Invariant v L := fun j _ _ γ => preserves v j (a j) (b j) _ γ
  exact DeligneSystems.realizes v L s (DeligneSystems.flat v L p)

def Claims := ∀ {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P}, Variation M →
  ∀ {d l : ℕ},Span M d l → Nonempty (Layers M d l) → (∀ j : Fin l,Loops M d j ∧ Paths M d j) → Realized M d l

theorem verified : Claims :=
  fun v _ _ h C w => realize v h C.some (fun j => trivial v j (w j).1) (fun j => filtered v j (w j).2)

end SharpPeriods.ConstantGrades
