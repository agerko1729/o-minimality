module

public import PeriodPrimitiveDisc.Type

@[expose] public section

/-!
# The three Hodge–Riemann relations descend to the geometric primitive grades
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
variable (m : SchmidPrimitive.Polarized deg (SchmidGeometric.pure T D h C G Y Q i B).Q
    (SchmidGeometric.N T D C G Y Q i B) (first T D C G Y Q i B) (second T D C G Y Q i B z))
  (j : ℕ)
include h v g m

theorem relations : PrimitiveBetti.Relations T i γ Z j := by
  have hz : 0<z.im := a.source ▸ ha 0
  have s' : 0<(e:ℝ)^j := pow_pos (Nat.cast_pos.mpr he) _
  have w (x : V₀) (t : x∈layer T i Z j) := index T D h C G Y Q i B Z g hz j t
  have q (p : ℤ) (x : V₀) (t : x∈types T i γ Z j p) := reindex T D h C G Y Q a ha i B Z v g j p t
  have f := PrimitiveBetti.decomposition T D h i j (SaitoNearby.canonical T D h C G Y Q a ha v).2
  have l (p : ℤ) : types T i γ Z j p≤layer T i Z j :=
    ((le_iSup (types T i γ Z j) p).trans_eq f.types).trans inf_le_left
  have zero (x y : V₀) (hx : x∈layer T i Z j) (hy : y∈layer T i Z j)
      (k' : SchmidPrimitive.primitiveForm (F).Q N j (q₀ x) (q₀ y)=0) : form T i γ j x y=0 := by
    rw [scales T D h C G Y Q a ha i B Z v j hx.1 hy.1,smul_eq_zero] at k'
    exact k'.resolve_left s'.ne'
  constructor
  · intro x a' y b' r'
    apply zero x y a' b'
    exact m.descends j _ _ (w x a').1 (w y b').1 (r'.imp (w x a').2.mpr (w y b').2.mpr)
  · intro p p' u x a' y b'
    apply zero x y (l _ a') (l _ b')
    exact m.orthogonal j _ _ _ _ (q p x a') (q p' y b') (by omega)
  intro p x a' y
  have t := l p a'
  have b := m.positive j _ _ (q p x a') (mt (w x t).2.mp y)
  rw [scales T D h C G Y Q a ha i B Z v j t.1 t.1,smul_comm] at b
  exact (smul_pos_iff_of_pos_left s').mp b


end SharpPeriods.PrimitiveDisc
