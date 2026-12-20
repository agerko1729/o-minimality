module

public import PeriodIntrinsicFibers.Presentation

@[expose] public section

/-!
# Canonical geometric boundary comparison for products with ordered markings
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
variable [Smooth S.hom] [LocallyOfFiniteType L.hom] [CompactSpace L.left] [IsClosedImmersion i.left]
  [T2Space (Point X)] (b : Fin n → (S ⟶ X)) (h : ProjectiveMotion.Distinct b) (v : d.Above i b) (k : ℕ)
local notation "D" => d.graph i b h v
local notation "P" => ProjectiveMotion.pair p i D k

def start (k : ℕ) := if k=1 then 0 else k
def length (k : ℕ) := if k=1 then 2 else 1
def Good (U : Pair S) := ∃ M : Structure U,System U M ∧ DeligneSystems.Admissible M (start U.degree) (length U.degree)
namespace Product
theorem actual [Pure X] : System P (ProjectiveMotion.M p i D k) := by
  intro x
  let e := d.fiberIso x
  have s := d.incidence i b h v k x
  have a := ordinary ((ProjectiveMotion.labels p i D).finite x) k
  apply rebase e s a
  have r : (IntrinsicFibers.iso e s).hom=(GraphProduct.iso p i D x).hom := by
    apply pair_ext
    ext y
    exact (d.match_point i b h v x y).symm
  rw [r]
  exact ProjectiveMotion.matches_iso p i D k x

theorem ordered [PureIntrinsic.Projective X] [IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] :
    Good P := by
  obtain ⟨a,t⟩ := ProjectiveMotion.standard p i D b (fun _ _ => rfl)
  have := a
  refine ⟨_,d.actual i b h v k,?_⟩
  change DeligneSystems.Admissible (ProjectiveMotion.M p i D k) (start k) (length k)
  by_cases f : k=1 <;> simpa only [start,length,ProjectiveMotion.admissible,f,ite_true,ite_false] using (t.variation k).2
end Product


end SharpPeriods.IntrinsicFibers
