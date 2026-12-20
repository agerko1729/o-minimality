module

public import PeriodApparentPeriods.Theorem

@[expose] public section

/-!
# Smooth open presentations of a relative cycle system
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

def Local : Prop :=
  ∀ x : S.left, ∃ (X : Schemes.Space) (_ : Smooth X.hom) (j : X ⟶ S) (_ : IsOpenImmersion j.left)
    (M : X.left.Modules) (_ : SheafOfModules.IsLocallyFree M) (_ : SheafOfModules.IsFiniteType M) (F : Connection M),
      x ∈ range j.left ∧ WeylKatz.Bundle.Global F ∧ Nonempty (Link P (Schemes.along j) F)

structure Tile where
  X : Schemes.Space
  [smooth : Smooth X.hom]
  j : X ⟶ S
  [opened : IsOpenImmersion j.left]
  M : X.left.Modules
  [free : SheafOfModules.IsLocallyFree M]
  [finite : SheafOfModules.IsFiniteType M]
  F : Connection M
  arithmetic : WeylKatz.Bundle.Global F
  link : Link P (Schemes.along j) F
  C : Chart M

attribute [instance] Tile.smooth Tile.opened Tile.free Tile.finite
namespace Tile
variable {P} (T : Tile P)

abbrev r := T.C.r
abbrev enter := (Op.chart T.C.U).enter ≫ T.j
instance immersion : IsOpenImmersion T.enter.left := by
  have := (Op.chart T.C.U).opened
  change IsOpenImmersion ((Op.chart T.C.U).enter.left ≫ T.j.left)
  infer_instance
def O := T.enter.left.opensRange
end Tile

theorem Local.cover (h : Local P) (x : S.left) : ∃ T : Tile P, x ∈ T.O := by
  obtain ⟨X,hs,j,ho,M,hf,hn,F,⟨y,rfl⟩,ha,⟨e⟩⟩ := h x
  obtain ⟨C,hC,_⟩ := shrink M ⊤ y trivial
  refine ⟨⟨X,j,M,F,ha,e,C⟩,?_⟩
  have he : range (Op.chart C.U).enter.left = C.U.val := C.U.property.range_fromSpec
  obtain ⟨z,hz⟩ := he.symm.subset hC
  exact ⟨z,congrArg j.left hz⟩

end
end SharpPeriods.GeometricGlue
