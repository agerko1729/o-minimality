module

public import PeriodPrimitiveDisc.Pair

@[expose] public section

/-!
# The sign and ramification factor of the primitive Betti polarization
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
include h ha
theorem log {x : V₀} (hx : x∈U₀) : N *ᵥ q₀ x= -(e:ℂ) • q₀ (N₀ x) := by
  have t : 0<z.im := by simpa using ha 0
  let w := (H₀).symm x
  have u : w∈high T D C G Y Q i := (fibers T D h C G Y Q t _ x).mpr hx
  have l := BoundaryTransport.log D C G Y Q a ha w
  rw [show H₀ w=x from (H₀).apply_symm_apply x] at l
  change (turn • B.matrix Q.B.vecMulLinear) *ᵥ B.q w= -(e:ℂ) • B.q ((H₀).symm (N₀ x))
  rw [l,LinearEquiv.symm_apply_apply,map_smul,smul_smul,smul_mulVec,
    B.acts Q.B.vecMulLinear (SchmidGeometric.stable T D h C G Y Q i.castSucc) u]
  congr 1
  field_simp

include v
theorem power (j : ℕ) {x : V₀} (hx : x∈U₀) : N^j *ᵥ q₀ x= (-(e:ℂ))^j • q₀ ((N₀^j) x) := by
  have q := (SaitoNearby.canonical T D h C G Y Q a ha v).2
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' N,pow_succ' N₀,Module.End.mul_apply,← mulVec_mulVec,ih,mulVec_smul,
      log T D h C G Y Q a ha i B (PrimitiveBetti.stable_power T D h i j q hx),smul_smul,← pow_succ]

theorem scales (j : ℕ) {x y : V₀} (hx : x∈U₀) (hy : y∈U₀) :
    SchmidPrimitive.primitiveForm (F).Q N j (q₀ x) (q₀ y) =
      (e:ℝ)^j • form T i γ j x y := by
  have t : 0<z.im := by simpa using ha 0
  have q := (SaitoNearby.canonical T D h C G Y Q a ha v).2
  have g := normalized T D h C G Y Q i B t x _ hx (PrimitiveBetti.stable_power T D h i j q hy)
  rw [SchmidPrimitive.primitiveForm,smul_pow,smul_mulVec,power T D h C G Y Q a ha i B Z v j hy,
    smul_smul,SchmidPrimitive.scale_right]
  change _ * Hodge.gram _ _ _=_
  rw [g,form,Complex.real_smul,Complex.ofReal_pow,Complex.ofReal_natCast,← mul_pow,
    show Complex.I * -(e:ℂ)=(e:ℂ) * (-Complex.I) by ring,mul_pow,mul_assoc]


end SharpPeriods.PrimitiveDisc
