module

public import PeriodPrimitiveDisc.Aligned

@[expose] public section

/-!
# Specialization of each intrinsic primitive Hodge type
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
include h v
theorem first_mem (p : ℤ) (m : x∈U₀) (w : x∈Z.flags.flag false p) : q₀ x∈X₀ (p-T.a i) := by
  have t : 0<z.im := a.source ▸ ha 0
  change x∈Z.F p at w
  rw [v.1,KashiwaraDisc.F,Submodule.mem_map_equiv] at w
  rw [first,show T.a i+(p-T.a i)=p by omega]
  exact ⟨_,⟨(fibers T D h C G Y Q t _ x).mpr m,w⟩,rfl⟩

theorem second_mem (p : ℤ) (m : x∈U₀) (w : x∈Z.flags.flag true p) : q₀ x∈Y₀ (u₀+1-p-T.a i) := by
  have t : 0<z.im := a.source ▸ ha 0
  change x∈(Z.F p).comap (MixedStrictness.starV P ξ) at w
  rw [v.1,← SchmidDisc.bar_map,Submodule.mem_map_equiv] at w
  rw [second,show u₀+1-(T.a i+(u₀+1-p-T.a i))=p by omega]
  exact ⟨_,⟨(fibers T D h C G Y Q t _ x).mpr m,w⟩,rfl⟩

include g
theorem reindex (j : ℕ) (p : ℤ) (w : x∈types T i γ Z j p) :
    q₀ x∈SchmidPrimitive.Representatives deg N X₀ Y₀ j (p-T.a i) := by
  have t : 0<z.im := a.source ▸ ha 0
  have m := PrimitiveBetti.decomposition T D h i j (SaitoNearby.canonical T D h C G Y Q a ha v).2
  have b : x∈primitive T i γ Z j := (le_iSup (types T i γ Z j) p).trans_eq m.types w
  refine ⟨primitive_index T D h C G Y Q a ha i B Z v g j b,?_,?_⟩
  · obtain ⟨y,⟨d',s⟩,u,k',rfl⟩ := Submodule.mem_sup.mp w.1
    rw [map_add]
    exact Submodule.add_mem_sup (first_mem T D h C G Y Q a ha i B Z v p s.1.1 d')
      ((index T D h C G Y Q i B Z g t j k'.1).2.mpr k')
  obtain ⟨y,⟨d',s⟩,u,k',rfl⟩ := Submodule.mem_sup.mp w.2
  have e' := second_mem T D h C G Y Q a ha i B Z v (u₀+j-p) s.1.1 d'
  rw [show u₀+1-(u₀+j-p)-T.a i=p-T.a i-j+1 by omega] at e'
  rw [map_add]
  exact Submodule.add_mem_sup e' ((index T D h C G Y Q i B Z g t j k'.1).2.mpr k')


end SharpPeriods.PrimitiveDisc
