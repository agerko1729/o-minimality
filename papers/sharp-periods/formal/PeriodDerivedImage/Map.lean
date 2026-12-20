module

public import PeriodDerivedImage.Cycles
public import PeriodDerivedImage.Sheaves
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

@[expose] public section

/-!
# Left exact functors on a sequence of cycles
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

open HomologicalComplex
variable {C : Type*} [Category* C] [Abelian C]
variable (K : CochainComplex C ℤ)

variable {D : Type*} [Category* D] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]

abbrev onComplex := F.mapHomologicalComplex (ComplexShape.up ℤ)

/-- The incoming differential need only remain epic onto the
images of the cycles. A left exact functor preserves the outgoing
kernel automatically. -/
theorem map_exact (i j : ℤ) (hj : i+1 = j) (h : Epi (F.map (K.toCycles i j))) :
    ((onComplex F).obj K).ExactAt j := by
  have := h
  let L := (onComplex F).obj K
  have hn : (ComplexShape.up ℤ).next j = j+1 := ComplexShape.next_eq' _ rfl
  let p := KernelFork.mapIsLimit _ (K.cyclesIsKernel j (j+1) hn) F
  let q := L.cyclesIsKernel j (j+1) hn
  let e : F.obj (K.cycles j) ≅ L.cycles j := p.conePointUniqueUpToIso q
  have we : e.hom ≫ L.iCycles j = F.map (K.iCycles j) :=
    p.conePointUniqueUpToIso_hom_comp q WalkingParallelPair.zero
  have t : L.toCycles i j = F.map (K.toCycles i j) ≫ e.hom := by
    apply (cancel_mono (L.iCycles j)).mp
    rw [L.toCycles_i, Category.assoc, we, ← F.map_comp, K.toCycles_i]
    rfl
  apply (exact_epi L i j hj).mpr
  rw [t]
  infer_instance

end SharpPeriods.DerivedImage
