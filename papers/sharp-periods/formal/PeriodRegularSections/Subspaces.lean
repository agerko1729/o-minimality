module

public import PeriodRegularSections.Gluing
public import PeriodMixedFlags

@[expose] public section

/-!
# Subbundles spanned by algebraic Betti sections
-/

noncomputable section

namespace SharpPeriods.RegularSections

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (C : Chart D.M)


variable {ι : Type} (b : ι → Sect P)

abbrev span : HodgeWeights.Flag P := fun x => Submodule.span ℂ (range (fun i => b i x))

theorem generated (h : ∀ i,Algebraic D (b i)) : MixedFlags.Generated D (span b) := by
  intro x U hx v hv
  let A := MixedFlags.sections D (span b) U.val
  let E := MixedFlags.read D x hx
  change ∃ s∈A,E s=v
  change v∈Submodule.span ℂ _ at hv
  induction hv using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨s,hs,_⟩ := h i U.val
    refine ⟨s,(MixedFlags.mem D _).mpr (fun p hp => ?_),hs x hx⟩
    rw [hs p hp]
    exact Submodule.subset_span (mem_range_self i)
  | zero => exact ⟨0,A.zero_mem,map_zero E⟩
  | add a b _ _ e f =>
    obtain ⟨u,hu,rfl⟩ := e
    obtain ⟨w,hw,rfl⟩ := f
    exact ⟨u+w,A.add_mem hu hw,map_add E _ _⟩
  | smul c a _ e =>
    obtain ⟨u,hu,rfl⟩ := e
    let k : Γ(S.left,U.val) := algebraMap ℂ (Op.ring U) c
    refine ⟨k • u,A.smul_mem k hu,?_⟩
    rw [show E (k • u)=_ from MixedFlags.scalar D hx u k,MixedFlags.constant U hx c]

theorem subbundle [Fintype ι] (h : ∀ i,Algebraic D (b i))
    (k : ∀ x,LinearIndependent ℂ (fun i => b i x)) : HodgeFlags.Step D (span b) := by
  refine MixedFlags.algebraic D (span b) (generated D b h) ?_
  exact fun x => .of_forall fun y => (finrank_span_eq_card (k y)).trans (finrank_span_eq_card (k x)).symm


end SharpPeriods.RegularSections
