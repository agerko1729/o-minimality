module

public import PeriodDeligneIntegralCurves

@[expose] public section

/-! # Closed supports and the induced complex points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClosedSupports
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}
variable (Z:Closeds X.left)
abbrev ideal := IdealSheafData.vanishingIdeal Z
abbrev source : Space := Over.mk ((ideal Z).subschemeι ≫ X.hom)
def inclusion : source Z ⟶ X := Over.homMk (ideal Z).subschemeι rfl
instance : IsClosedImmersion (inclusion Z).left := inferInstanceAs (IsClosedImmersion (ideal Z).subschemeι)
instance [LocallyOfFiniteType X.hom] : LocallyOfFiniteType (source Z).hom :=
  IntegralChains.of_closed (inclusion Z)
instance [CompactSpace X.left] : CompactSpace (source Z).left :=
  IntegralChains.compact (inclusion Z)
instance [IsSeparated X.hom] : IsSeparated (source Z).hom := by rw [←(inclusion Z).w];infer_instance

theorem support : range (inclusion Z).left=(Z:Set X.left) :=
  (IdealSheafData.range_subschemeι _).trans (IdealSheafData.coe_support_vanishingIdeal _)
abbrev complex : Mark X := origin ⁻¹' (Z:Set X.left)
theorem points [LocallyOfFiniteType X.hom] : range (along (inclusion Z))=complex Z := by
  rw [closed_image,support]

def Algebraic (M:Mark X) := ∃Z:Closeds X.left,M=complex Z
theorem immersion [LocallyOfFiniteType X.hom] (i:Y⟶X) [IsClosedImmersion i.left] :
    Algebraic (range (along i)) := by
  have := IntegralChains.of_closed i
  exact ⟨⟨_,i.left.isClosedEmbedding.isClosed_range⟩,closed_image i⟩
theorem finite [LocallyOfFiniteType X.hom] (m:M.Finite) : Algebraic M := by
  obtain ⟨P⟩ := DeligneMarked.presents m
  rw [←P.real];exact immersion P.i

namespace Algebraic
variable (m:Algebraic M)
include m
theorem union (n:Algebraic N) : Algebraic (M∪N) := by
  obtain ⟨Z,rfl⟩ := m
  obtain ⟨W,rfl⟩ := n
  exact ⟨Z⊔W,rfl⟩
theorem pull (f:Y⟶X) : Algebraic (pre f M) := by
  obtain ⟨Z,rfl⟩ := m
  refine ⟨⟨f.left ⁻¹' Z,Z.isClosed.preimage f.left.continuous⟩,?_⟩
  ext x;change origin (along f x)∈Z ↔ f.left (origin x)∈Z
  rw [origin_along]
end Algebraic

end SharpPeriods.DeligneClosedSupports


end

/-! ## Excision over algebraic closed markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneClosedSupports
open CategoryTheory AlgebraicGeometry Schemes RelativeBetti
open scoped Schemes AlgebraicGeometry
open TopologicalSpace (Closeds)
open Scheme (IdealSheafData)
open DeligneMarked (Mark)
open DeligneExceptional (pair pre)
variable {X Y:Space} {M N:Mark X}
namespace Algebraic
variable [LocallyOfFiniteType X.hom] (m:Algebraic M)
include m
theorem closed : IsClosed M := by
  obtain ⟨Z,rfl⟩ := m
  rw [←points]
  exact (closed_embedding (inclusion Z)).isClosed_range

variable [CompactSpace X.left]
theorem full (k:ℕ) : Hodge.Full (lattice (pair M) k) := by
  obtain ⟨Z,rfl⟩ := m
  rw [←points]
  have := IntegralChains.finite_closed (inclusion Z) k
  exact RelativeBetti.full _ k

open RelativeBetti.BaseChange in
theorem retract [IsSeparated X.hom] : Hyperdescent.Deforms M := by
  have := DeligneModification.hausdorff X
  obtain ⟨Z,rfl⟩ := m
  rw [←points]
  exact DeligneModification.retract (Marked.deforms (fun C => Padding.image_valid C (inclusion Z))
    (fun C => Padding.image_valid C (inclusion Z)) (closed_embedding (inclusion Z)).isClosed_range)
end Algebraic

structure Claims : Prop where
  lift : ∀(X:Space) [LocallyOfFiniteType X.hom] (Z:Closeds X.left),range (along (inclusion Z))=complex Z
  relative : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (M:Mark X),Algebraic M → IsClosed M ∧ Hyperdescent.Deforms M ∧ ∀k,Hodge.Full (lattice (pair M) k)
theorem verified : Claims := ⟨fun _ _ Z => points Z,fun _ _ _ _ _ m => ⟨m.closed,m.retract,m.full⟩⟩

end SharpPeriods.DeligneClosedSupports
