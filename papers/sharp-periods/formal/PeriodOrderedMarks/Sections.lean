module

public import PeriodOrderedMarks.Tuple

@[expose] public section

/-!
# Collisions and omitted sheets give closed and open loci
-/

noncomputable section

namespace SharpPeriods.OrderedMarks

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ join)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X S T Z : Space} {n : ℕ}

open IntrinsicFibers (condition)
variable {q : Z ⟶ S} [IsFinite q.left] [Etale q.left] (A : Tuple q n)
namespace Tuple
def sheet (j : Fin n) : A.T ⟶ A.B := join _ _ (A.m j) (𝟙 _) ((A.first j).trans (Category.id_comp _).symm)
omit [IsFinite q.left] [Etale q.left] in
theorem identity (j) : A.sheet j ≫ A.r=𝟙 _ := Schemes.join_snd _ _ _ _ _
omit [IsFinite q.left] [Etale q.left] in
theorem reads (j) : A.sheet j ≫ pr₁ q A.g=A.m j := Schemes.join_fst _ _ _ _ _
instance closed (j) : IsClosedImmersion (A.sheet j).left := by
  have : IsClosedImmersion ((A.sheet j).left ≫ A.r.left) := by
    rw [show (A.sheet j).left ≫ A.r.left=𝟙 _ from congrArg Over.Hom.left (A.identity j)]
    infer_instance
  exact IsClosedImmersion.of_comp _ A.r.left

instance unramified (j) : Etale (A.sheet j).left := by
  have : Etale ((A.sheet j).left ≫ A.r.left) := by
    rw [show (A.sheet j).left ≫ A.r.left=𝟙 _ from congrArg Over.Hom.left (A.identity j)]
    infer_instance
  exact Etale.of_comp _ A.r.left

abbrev span (j : Fin n) := range (A.sheet j).left
theorem clopen (j) : IsClopen (A.span j) :=
  ⟨(A.sheet j).left.isClosedEmbedding.isClosed_range,(A.sheet j).left.isOpenMap.isOpen_range⟩

def errorSet := (⋃ j,A.span j)ᶜ ∪ ⋃ j,⋃ k,⋃ (_ : j≠k),A.span j ∩ A.span k
def domain := (A.r.left '' A.errorSet)ᶜ
theorem defects : IsClopen A.errorSet :=
  (isClopen_iUnion_of_finite A.clopen).compl.union (isClopen_iUnion_of_finite fun j =>
    isClopen_iUnion_of_finite fun k => isClopen_iUnion_of_finite fun _ => (A.clopen j).inter (A.clopen k))
theorem valid : IsClopen A.domain :=
  (show IsClopen (A.r.left '' A.errorSet) from
    ⟨A.r.left.isClosedMap _ A.defects.1,A.r.left.isOpenMap _ A.defects.2⟩).compl
end Tuple


end SharpPeriods.OrderedMarks
