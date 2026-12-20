module

public import PeriodPrimitiveBetti.Theorem
public import PeriodSchmidPrimitive.Theorem

@[expose] public section

/-!
# Transport of the initial polarization to the reference cohomology fiber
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


abbrev chart : V₀ →ₗ[ℂ] Vec r := B.q.comp (H₀).symm.toLinearMap
abbrev M (j : ℤ) := (Z.W j).comap (H₀).toLinearMap

include h
theorem gram {w : ℂ} (t : 0<w.im) {x y : Vec C.r} (hx : x∈high T D C G Y Q i) (hy : y∈high T D C G Y Q i) :
    Hodge.gram (F).Q (B.q x) (B.q y)=
    value T (point D C G Y (e*w)) i (H D C G Y (e*w) x) (H D C G Y (e*w) y) := by
  have f := SchmidGeometric.moving T D h C G Y Q i
  have m := (f.inner_eq B t (B.q x) (B.q y))
  have v' := ((SchmidGeometric.variation T D h).fibre _).descends i _ _ _ _
    ((f.high w t x).mp hx) ((f.high w t y).mp hy)
    (SchmidGeometric.difference T D h C G Y Q i B t x hx)
    (SchmidGeometric.difference T D h C G Y Q i B t y hy)
  have a' := SchmidFrames.scale t he
  exact m.trans (v'.symm.trans (PrimitiveBetti.compare T D h _ _ _ _
    ((BoundaryTransport.fibers D C G Y T h Q a' _ _).mpr hx) ((BoundaryTransport.fibers D C G Y T h Q a' _ _).mpr hy)))

theorem fibers (t : 0<z.im) (s : Fin (l+1)) (x : V₀) :
    (H₀).symm x∈W D C G Y T Q s ↔ x∈weights T ξ s := by
  rw [← BoundaryTransport.fibers D C G Y T h Q t,LinearEquiv.apply_symm_apply]

theorem normalized (t : 0<z.im) (x y : V₀) (hx : x∈U₀) (hy : y∈U₀) :
    Hodge.gram (F).Q (chart T D C G Y Q i B x) (chart T D C G Y Q i B y)=value T ξ i x y := by
  let b : ℂ := ((e:ℝ)⁻¹:ℝ)*z
  have b' : 0<b.im := by
    simp only [b,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]
    positivity
  have e' : (e:ℂ)*b=z := by
    rw [show b=(e:ℂ)⁻¹*z by simp [b],← mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr he.ne'),one_mul]
  have q := gram T D h C G Y Q i B b' ((fibers T D h C G Y Q t i.succ x).mpr hx)
    ((fibers T D h C G Y Q t i.succ y).mpr hy)
  rw [e',LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at q
  exact q


end SharpPeriods.PrimitiveDisc
