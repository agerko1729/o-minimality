module

public import PeriodCech.ComplexMap
public import PeriodCech.RegularGluing

@[expose] public section

/-!
# Gluing complex affine charts and relative loci
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

open SharpLN.LN Boxes
open Sphere (read write CSpace)

/-- A finite atlas of complex points with regular gluing and
regular projection to affine parameter coordinates. Neighborhoods
are taken in the usual complex topology. -/
structure ComplexGluing (a m : ℕ) where
  dim : Fin m → ℕ
  domain : ∀ i, Set (CSpace (dim i))
  part : ∀ i, Set (CSpace (dim i))
  inside : ∀ i, part i ⊆ domain i
  param : ∀ i, ComplexMap (domain i) (univ : Set (CSpace a))
  total : ∀ i x, x ∈ domain i → ∃ z, (param i).identifies x z
  change : ∀ i j, ComplexMap (domain i) (domain j)
  reflexive : ∀ i x, x ∈ domain i → (change i i).identifies x x
  symmetric : ∀ i j x y, x ∈ domain i → (change i j).identifies x y → (change j i).identifies y x
  transitive : ∀ i j k x y z, x ∈ domain i → (change i j).identifies x y →
    (change j k).identifies y z → (change i k).identifies x z
  base : ∀ i j x y z, x ∈ domain i → (change i j).identifies x y →
    (param i).identifies x z → (param j).identifies y z
  pair : ∀ i j x y, x ∈ domain i → (change i j).identifies x y → (x ∈ part i ↔ y ∈ part j)

namespace ComplexGluing

variable {a m : ℕ} (A : ComplexGluing a m)

def real : RegularGluing (a+a) m where
  dim i := A.dim i + A.dim i
  domain i := realSet (A.domain i)
  relative i := {x | read x.val ∈ A.part i}
  param i := (A.param i).real
  total i x := by
    obtain ⟨z,hz⟩ := A.total i _ x.2
    let y : realSet (univ : Set (CSpace a)) := ⟨write z,mem_univ _⟩
    refine ⟨y,((A.param i).real_iff _ _).mpr ?_⟩
    simpa only [y,Sphere.read_write] using hz
  change i j := (A.change i j).real
  reflexive i x := (ComplexMap.real_iff _ _ _).mpr (A.reflexive _ _ x.2)
  symmetric i j x y h := (ComplexMap.real_iff _ _ _).mpr
    (A.symmetric _ _ _ _ x.2 ((ComplexMap.real_iff _ _ _).mp h))
  transitive i j k x y z h h' := (ComplexMap.real_iff _ _ _).mpr
    (A.transitive _ _ _ _ _ _ x.2 ((ComplexMap.real_iff _ _ _).mp h) ((ComplexMap.real_iff _ _ _).mp h'))
  base i j x y z h h' := ((A.param j).real_iff y z).mpr
    (A.base _ _ _ _ _ x.2 ((ComplexMap.real_iff _ _ _).mp h) (((A.param i).real_iff x z).mp h'))
  pair i j x y h := A.pair _ _ _ _ x.2 ((ComplexMap.real_iff _ _ _).mp h)

theorem relative_image (i : Fin m) : Subtype.val '' A.real.relative i = realSet (A.part i) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact hy
  exact fun h => ⟨⟨x,A.inside _ h⟩,h,rfl⟩

end ComplexGluing
end SharpPeriods.Cech
