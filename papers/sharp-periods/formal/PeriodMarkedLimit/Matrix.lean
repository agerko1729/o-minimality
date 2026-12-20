module

public import PeriodMarkedLimit.Local

@[expose] public section

/-!
# The complete period matrix of the shifted Hodge frame
-/

noncomputable section

namespace SharpPeriods.MarkedLimit

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)
open Filter
open RelativeBetti.Monodromy (left punctured parameter Lifted)
open RelativeBetti.DiscMonodromy (Germ Meromorphic Near)
open MarkedDisc (Parts Data Reads limiting)
open MarkedVariation (graph mixed)
open AdmissibleBetti (NC)
variable {r : ℝ} (g : C(punctured r,Pt B))


namespace Extension
open MarkedLine (Index Cuts)
open DeligneLineHodge (L W₀)
open PuncturePeriods (turn turn_ne)
open RationalHodge (Rational)
variable {S : Type} [TopologicalSpace S] (F : MarkedMotion.Family S n m) (x : S)
  (A : MarkedMotion.ArrayLog n m) (s : Cuts (F.distinct x))

def lift (i : Fin n) : F.V x := turn⁻¹ • F.frame x A (.inr i)

theorem mem (i : Fin n) : lift F x A i∈MarkedWeights.graph F x A :=
  Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

theorem span_eq : MarkedWeights.graph F x A=Submodule.span ℂ (range (lift F x A)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩;exact mem F x A i))
  rintro _ ⟨i,rfl⟩
  have e : F.frame x A (.inr i)=turn • lift F x A i := (smul_inv_smul₀ turn_ne _).symm
  dsimp only
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

theorem evaluate (i : Fin n) (v : RelativeBetti.H (MarkedLine.pair (F.a x) (F.b x)) 1) :
    lift F x A i v=turn⁻¹ * (MarkedLine.omega (F.distinct x) i v - ∑ j,A i j * MarkedLine.eta (F.distinct x) j v) := by
  rw [lift,F.frame_right,MarkedMotion.shift]
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.sum_apply,smul_eq_mul]

theorem circle (i k : Fin n) : lift F x A i (s.cycle ℂ (.inr k))=if i=k then 1 else 0 := by
  rw [evaluate F x A i (s.cycle ℂ _)]
  simp only [s.omega_loop,s.eta_loop,
    mul_zero,Finset.sum_const_zero,sub_zero,mul_ite,inv_mul_cancel₀ turn_ne]

theorem ray (i : Fin n) (j : Fin m) :
    lift F x A i (s.cycle ℂ (.inl j))=turn⁻¹*(s.logs j i-A i j) := by
  rw [evaluate F x A i (s.cycle ℂ _)]
  simp only [s.omega_ray,s.eta_ray,mul_ite,
    mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
end Extension


end SharpPeriods.MarkedLimit
