module

public import PeriodMarkedScheme.Flags

@[expose] public section

/-!
# The relative constants define a rational weight local system
-/

noncomputable section

namespace SharpPeriods.MarkedScheme

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)


open RationalHodge (Rational within fractions)
variable [Smooth (affine B).hom]
open RelativeBetti.Monodromy (forms)
open MarkedWeights (centers)

theorem defined_span {E : Type} [AddCommGroup E] [Module ℂ E] (L : Set E) {s : Set E}
    (h : s ⊆ L) : Rational L (Submodule.span ℂ s) := by
  let U := Submodule.span ℂ s
  refine Submodule.map_injective_of_injective (f:=U.subtype) Subtype.val_injective ?_
  rw [Submodule.map_subtype_top,Submodule.map_span]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨x,_,rfl⟩;exact x.property
  exact fun x hx => ⟨⟨x,Submodule.subset_span hx⟩,h hx,rfl⟩

theorem defined (x : Pt B) (i : Fin 3) : Rational ((pair M).lattice.carrier x) (W M x i) := by
  fin_cases i
  · change Rational _ ⊥
    rw [← Submodule.span_empty]
    exact defined_span _ (empty_subset _)
  · change Rational _ (bottom M x)
    rw [bottom,MarkedWeights.bottom,Submodule.map_span]
    refine defined_span _ ?_
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact (integral M x _).mpr (MarkedWeights.integral (model M) x j)
  change Rational _ ⊤
  let s := MarkedLine.cuts ((model M).distinct x)
  let b := s.betti.dualBasis.map (read M x)
  rw [← b.span_eq]
  refine defined_span _ ?_
  rintro _ ⟨j,rfl⟩
  rw [show b j=read M x (s.dual j) by rw [show b=s.betti.dualBasis.map (read M x) from rfl,
    Module.Basis.map_apply,s.dual_eq]]
  exact (integral M x _).mpr (s.dual_integral j)

theorem weights : AdmissibleBetti.Weights (W M) centers :=
  ⟨fun _ => rfl,fun _ => rfl,increases M,MarkedWeights.strict.monotone,parallel M,
    fun x i => (RationalHodge.rational_iff _ _).mp (defined M x i)⟩


end SharpPeriods.MarkedScheme
