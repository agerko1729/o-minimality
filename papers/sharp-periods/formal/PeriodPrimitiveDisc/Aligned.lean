module

public import PeriodPrimitiveDisc.Logarithm

@[expose] public section

/-!
# Alignment of the actual and rescaled graded stalks
-/

noncomputable section

namespace SharpPeriods.PrimitiveDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical ComplexOrder Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraDisc (point Limit centers)
open PrimitiveBetti (value layer base primitive types form Comparison Polarized)
open SchmidCoordinates (Aligned)
variable (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r)
  (Z : Mixed (P.lattice.carrier (point D C G Y z))) (v : Limit T D C G Y Q a ha Z)
local notation "ξ" => point D C G Y z
local notation "γ" => loop D C G Y a ha
local notation "H₀" => H D C G Y z
local notation "N₀" => AdmissibleBetti.NC P γ
local notation "V₀" => MixedComparison.V P ξ
local notation "U₀" => PrimitiveBetti.upper T ξ i
local notation "u₀" => k (Fin.val i)
local notation "N" => SchmidGeometric.N T D C G Y Q i B
local notation "F" => SchmidGeometric.pure T D h C G Y Q i B

local notation "q₀" => chart T D C G Y Q i B (z:=z)
variable {deg : Fin r → ℤ} (g : Aligned B deg (k i.val) (M D C G Y Z))
open SchmidScale (weight)
open SchmidDisc (first second)
local notation "X₀" => first T D C G Y Q i B
local notation "Y₀" => second T D C G Y Q i B z
variable {x : MixedComparison.V P (point D C G Y z)}
include h g
theorem weight_iff (t : 0<z.im) (w : x∈U₀) (j : ℤ) :
    q₀ x∈weight deg j ↔ x∈weights T ξ i.castSucc ⊔ Z.W (u₀+j) := by
  have a' := (fibers T D h C G Y Q t i.succ x).mpr w
  have m : (M D C G Y Z (u₀+j)).map (H₀).toLinearMap=Z.W (u₀+j) :=
    Submodule.map_comap_eq_of_surjective (H₀).surjective _
  rw [← KashiwaraRank.weight T D h C G Y Q t i.castSucc,← m,← Submodule.map_sup,Submodule.mem_map_equiv]
  have b := B.mod_low (X:=M D C G Y Z (u₀+j)) a'
  rw [g j] at b
  exact b.symm

theorem index (t : 0<z.im) (j : ℕ) (b : x∈layer T i Z j) :
    q₀ x∈weight deg j ∧ (q₀ x∈weight deg ((j:ℤ)-1) ↔ x∈base T i Z j) := by
  have e := weight_iff T D h C G Y Q i B Z g t b.1
  refine ⟨(e j).mpr (Submodule.mem_sup_right b.2),?_⟩
  rw [e,← add_sub_assoc]
  exact ⟨fun f => ⟨b,f⟩,fun f => f.2⟩

include v
theorem primitive_index (j : ℕ) (b : x∈primitive T i γ Z j) :
    q₀ x∈weight deg j ∧ N^(j+1) *ᵥ q₀ x∈weight deg (-(j:ℤ)-3) := by
  have t : 0<z.im := a.source ▸ ha 0
  have p := (SaitoNearby.canonical T D h C G Y Q a ha v).2
  refine ⟨(index T D h C G Y Q i B Z g t j b.1).1,?_⟩
  rw [power T D h C G Y Q a ha i B Z v _ b.1.1]
  apply Submodule.smul_mem
  apply (weight_iff T D h C G Y Q i B Z g t (PrimitiveBetti.stable_power T D h i (j+1) p b.1.1) _).mpr
  rw [show u₀+(-(j:ℤ)-3)=u₀-j-3 by omega]
  exact b.2


end SharpPeriods.PrimitiveDisc
