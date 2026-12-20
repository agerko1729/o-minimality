module

public import Mathlib.RingTheory.Localization.Module
public import PeriodSpecializationBoundary.Ascent

@[expose] public section

/-!
# Basis after tensor base change to any principal localization
-/

namespace SharpPeriods.SpecializationFree

open Submodule Function SharpPeriods.Lattice Nearby SpecializationBoundary

set_option autoImplicit false

noncomputable section

/-!
## Finite generic rank and a maximal independent family
-/

section Rank

variable (A N : Type) [CommRing A] [AddCommGroup N] [Module A N]

/-- Finite rank over the domain, without finite generation of the module. -/
def BoundedRank : Prop := ∃ r, ∀ k (v : Fin k → N), LinearIndependent A v → k ≤ r

def Spans (P : Submodule A N) : Prop := ∀ x : N, ∃ a : A, a ≠ 0 ∧ a • x ∈ P

variable {A N}

theorem finite_rank [IsDomain A] [Module.Finite A N] : BoundedRank A N :=
  ⟨Module.finrank A N,fun _ _ h => by simpa using h.fintype_card_le_finrank⟩

theorem generic_rank (L T : Type) [Field L] [Algebra A L] [IsFractionRing A L]
    [AddCommGroup T] [Module A T] [Module L T] [IsScalarTower A L T] [Module.Finite L T]
    (f : N →ₗ[A] T) [IsLocalizedModule (nonZeroDivisors A) f] : BoundedRank A N :=
  ⟨Module.finrank L T,fun _ _ h => by
    simpa using (h.of_isLocalizedModule L (nonZeroDivisors A) f).fintype_card_le_finrank⟩

theorem BoundedRank.maximal (h : BoundedRank A N) :
    ∃ k, ∃ v : Fin k → N, LinearIndependent A v ∧ Spans A N (span A (Set.range v)) := by
  classical
  obtain ⟨r,hr⟩ := h
  let P := fun k => ∃ v : Fin k → N, LinearIndependent A v
  have h₀ : P 0 := ⟨Fin.elim0,by rw [Fintype.linearIndependent_iff]; exact fun _ _ i => i.elim0⟩
  let k := Nat.findGreatest P r
  obtain ⟨v,hv⟩ := Nat.findGreatest_spec (Nat.zero_le r) h₀
  refine ⟨k,v,hv,fun x => ?_⟩
  by_contra! hn
  have he : LinearIndependent A (Fin.cons x v) :=
    hv.finCons' x v (fun a y hy hh => by
      by_contra hz
      exact hn a hz ((eq_neg_of_add_eq_zero_left hh).symm ▸ Submodule.neg_mem _ hy))
  exact Nat.not_succ_le_self k (Nat.le_findGreatest (hr _ _ he) (show P (k+1) from ⟨_,he⟩))

end Rank

/-!
## Clearing a finite number of sections into a generic full span
-/

section Integral

variable {A N : Type} [CommRing A] [IsDomain A] [AddCommGroup N] [Module A N]

theorem Spans.clear {P : Submodule A N} (h : Spans A N P) {ι : Type} [Fintype ι] (v : ι → N) :
    ∃ a : A, a ≠ 0 ∧ ∀ i, a • v i ∈ P := by
  classical
  choose b hb he using fun i => h (v i)
  refine ⟨∏ i, b i,Finset.prod_ne_zero_iff.mpr fun i _ => hb i,fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ b (Finset.mem_univ i),mul_smul]
  exact P.smul_mem _ (he i)

theorem finite_basis [Module.Finite A N] :
    ∃ (b : A) (r : ℕ) (v : Fin r → N), b ≠ 0 ∧ LinearIndependent A v ∧
      ∀ x : N, b • x ∈ span A (Set.range v) := by
  obtain ⟨r,v,hv,h⟩ := (finite_rank (A := A) (N := N)).maximal
  obtain ⟨k,u,hu⟩ := Module.Finite.exists_fin (R := A) (M := N)
  obtain ⟨b,hb,hb'⟩ := h.clear u
  have he : lower ⊤ b ≤ span A (Set.range v) := by
    rw [lower,map_le_iff_le_comap,← hu,span_le]
    rintro _ ⟨i,rfl⟩
    exact hb' i
  exact ⟨b,r,v,hb,hv,fun _ => he (lower_mem _ _ mem_top)⟩

end Integral

/-!
## A single localization making an arbitrary generically finite module free
-/

section Basis

variable {A N : Type} [CommRing A] [IsDomain A] [AddCommGroup N] [Module A N]

/-- A finite independent family spanning after inverting a. -/
def BasisOn (a : A) (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∃ (r : ℕ) (v : Fin r → N), LinearIndependent A v ∧ Full a (span A (Set.range v))

theorem basis_on {a : A} (h : Specialization.FiniteOn a N) :
    ∃ b : A, b ≠ 0 ∧ BasisOn (a*b) N := by
  obtain ⟨P,hp,hf⟩ := h
  have : Module.Finite A P := Module.Finite.iff_fg.mpr hp
  obtain ⟨b,r,v,hb,hv,hb'⟩ := finite_basis (A := A) (N := P)
  refine ⟨b,hb,r,P.subtype ∘ v,hv.map' P.subtype P.ker_subtype,fun x => ?_⟩
  let S := span A (Set.range (P.subtype ∘ v))
  obtain ⟨k,hk⟩ := hf x
  have hs : b • a^k • x ∈ S := by
    rw [show S = (span A (Set.range v)).map P.subtype by rw [map_span,← Set.range_comp]]
    exact ⟨b • (⟨a^k • x,hk⟩ : P),hb' _,rfl⟩
  refine ⟨k+1,?_⟩
  have he : (a*b)^(k+1) = (a * b^k) * (b*a^k) := by rw [pow_succ,mul_pow]; ac_rfl
  rw [he,mul_smul,mul_smul b]
  exact S.smul_mem _ hs

end Basis

/-!
## Basis after tensor base change to any principal localization
-/

section Localized

variable {A N B T : Type} [CommRing A] [AddCommGroup N] [Module A N] [CommRing B] [Algebra A B]
  [AddCommGroup T] [Module A T] [Module B T] [IsScalarTower A B T] {a : A}
  [IsLocalization.Away a B] (f : N →ₗ[A] T) (hf : IsBaseChange B f)

include hf in
theorem BasisOn.localized (h : BasisOn a N) : ∃ r, Nonempty (Module.Basis (Fin r) B T) := by
  have : IsLocalizedModule (Submonoid.powers a) f :=
    (isLocalizedModule_iff_isBaseChange _ B f).mpr hf
  obtain ⟨r,v,hv,ht⟩ := h
  let Q := span B (Set.range (f ∘ v))
  have he : (span A (Set.range v)).map f ≤ Q.restrictScalars A := by
    rw [map_span,← Set.range_comp,span_le]
    exact subset_span
  have hx (x : N) : f x ∈ Q := by
    obtain ⟨n,hn⟩ := ht x
    have hu : f (a^n • x) ∈ Q := he ⟨_,hn,rfl⟩
    rw [map_smul,← IsScalarTower.algebraMap_smul B,map_pow] at hu
    obtain ⟨u,he⟩ := (IsLocalization.Away.algebraMap_isUnit (S := B) a).pow n
    rw [← he] at hu
    simpa only [smul_smul,Units.inv_mul,one_smul] using Q.smul_mem (↑u⁻¹ : B) hu
  refine ⟨r,⟨Module.Basis.mk (hv.of_isLocalizedModule B (Submonoid.powers a) f) ?_⟩⟩
  intro y _
  change y ∈ Q
  exact hf.inductionOn y hx (fun b _ h => Q.smul_mem b h) (fun _ _ h h' => Q.add_mem h h')

end Localized

end
end SharpPeriods.SpecializationFree
