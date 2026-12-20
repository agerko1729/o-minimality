module

public import PeriodAdmissibleScalars.Reconstruction
public import PeriodAdmissibleScalars.Equivalence

@[expose] public section

/-!
# Independence of coefficient field and basis
-/

noncomputable section

namespace SharpPeriods.AdmissibleScalars

open Set Function AdmissibleWeights
open RelativeMonodromy (Relative)

variable {K V L Z : Type} [Field K] [Field L]
  [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module L Z]
  {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
  {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}


open AdmissibleOperator (monodromy)
open Module

structure Claims : Prop where
  field : ∀ {K V L Z : Type} [Field K] [Field L] [AddCommGroup V] [Module K V]
    [AddCommGroup Z] [Module L Z] {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
    {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}
    [Algebra K L] [Module K Z] [IsScalarTower K L Z] {I : Type} [Fintype I]
    (b : Basis I K V) (d : Basis I L Z) (f : V →ₗ[K] Z), (∀ i,f (b i)=d i) →
    (∀ x,A (f x)=f (N x)) → (∀ i,U i=extend f.toAddMonoidHom (W i)) →
    Expansion N A W U f.toAddMonoidHom
  compare : ∀ {K V L Z : Type} [Field K] [Field L] [AddCommGroup V] [Module K V]
    [AddCommGroup Z] [Module L Z] {l : ℕ} {N : Module.End K V} {A : Module.End L Z}
    {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule L Z}
    {f : V →+ Z} [CharZero K] [CharZero L] {n e : ℕ} {c : Fin l → ℤ},
    Expansion N A W U f → Chain N W c → Chain A U c → e≠0 → (N^e-1)^n=0 →
    ((∃! M,Relative (monodromy n e N) W c M) ↔ (∃! J,Relative (monodromy n e A) U c J)) ∧
    ∀ M J,Relative (monodromy n e N) W c M → Relative (monodromy n e A) U c J →
    ∀ k,J k=extend f (M k) ∧ ∀ v,f v ∈ J k ↔ v ∈ M k
  frame : ∀ {K V Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup Z]
    [Module K Z] {l : ℕ} {N : Module.End K V} {A : Module.End K Z}
    {W : Fin (l+1) → Submodule K V} {U : Fin (l+1) → Submodule K Z}
    (e : V ≃ₗ[K] Z), (∀ v,A (e v)=e (N v)) → (∀ i v,e v ∈ U i ↔ v ∈ W i) →
    ∀ c j k,(tower N W c j k).map e.toLinearMap=tower A U c j k

theorem verified : Claims :=
  ⟨fun b d f i h w => expansion b d f i h w,
    fun h p q e n => ⟨h.solution p q e n,fun _ _ m j => h.agrees p q e n m j⟩,
    fun e t w => equivariant e t w⟩


end SharpPeriods.AdmissibleScalars
