module

public import PeriodIntrinsicFibers.Reindex

@[expose] public section

/-!
# Ordered sections in a trivialization recover the intrinsic marked structures
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}

open ProjectiveMotion (target base ambient total)
open Schemes (fiber inclusion pr₁ pr₂)
open DeligneRelativeCup (marks)
variable {L : Space} {p : L ⟶ S} {n : ℕ}
  (d : Product p X) (i : Z ⟶ L)
namespace Product
def points : Point L ≃ₜ Point S × Point X := (Schemes.pointHomeo d.iso).trans (ProjectiveMotion.product S X)
theorem components (x : Point L) : d.points x=(along p x,along d.coord x) := by
  change ((x ≫ d.iso.hom) ≫ base S X,(x ≫ d.iso.hom) ≫ target S X)=_
  rw [Category.assoc,Category.assoc,d.first];rfl

def Above (b : Fin n → (S ⟶ X)) := ∀ x,x∈range (along i) ↔ ∃ j,along (b j) (along p x)=along d.coord x

variable (b : Fin n → (S ⟶ X)) (h : ProjectiveMotion.Distinct b) (v : d.Above i b)
def graph : GraphProduct.Product (Y:=Point X) (along p) (range (along i)) n where
  e := d.points
  m j := ⟨along (b j),Schemes.continuous_along _⟩
  first x := congrArg Prod.fst (d.components x)
  distinct := h
  marked x := by rw [components];exact v x

variable [Smooth S.hom] [LocallyOfFiniteType L.hom] [CompactSpace L.left] [IsClosedImmersion i.left]
  [T2Space (Point X)] (k : ℕ) (x : Point S)
local notation "D" => d.graph i b h v
local notation "P" => ProjectiveMotion.pair p i D k
local notation "B'" => CompactMotion.Marking.marked (ProjectiveMotion.labels p i D) x
omit [LocallyOfFiniteType L.hom] [CompactSpace L.left] [IsClosedImmersion i.left] [T2Space (Point X)] in
theorem match_point (y : Point (fiber p x)) :
    (GraphProduct.iso p i D x).hom.right y=along (d.fiberIso x).hom y := by
  change (d.points (along (inclusion p x) y)).2=y ≫ inclusion p x ≫ d.coord
  rw [components]
  exact Category.assoc _ _ _

theorem incidence (y : Point (fiber p x)) : y∈marks P x ↔ along (d.fiberIso x).hom y∈B' := by
  rw [←d.match_point i b h v x]
  let J : pair (marks P x) ≅ pair B' := GraphProduct.iso p i D x
  change y∈marks P x ↔ J.hom.right y∈B'
  constructor
  · intro j
    have u := congrArg (fun f => f (⟨y,j⟩ : marks P x)) J.hom.w
    exact u ▸ (J.hom.left ⟨y,j⟩).prop
  intro j
  have u := congrArg (fun f => f (⟨_,j⟩ : B')) J.inv.w
  have v : J.inv.right (J.hom.right y)∈marks P x := u ▸ (J.inv.left ⟨_,j⟩).prop
  have a : J.inv.right (J.hom.right y)=y := congrArg (fun f => f.right y) J.hom_inv_id
  exact a ▸ v
end Product


end SharpPeriods.IntrinsicFibers
