module

public import PeriodPrimitiveDisc.Primitive

@[expose] public section

/-!
# Bounds on the primitive Hodge indices from the rescaled positive structure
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


theorem in_range {n r' : ℕ} {S' : SchmidSplit.Pieces r' (n+1)} {p : ℤ} {x : Vec r'}
    (u : x∈SchmidPrimitive.pure S' p) (w : x≠0) : 0≤p ∧ p≤n := by
  have y : ∃ j,S'.E j *ᵥ x≠0 := by
    by_contra! g
    exact w ((S'.sum x).symm.trans (Finset.sum_eq_zero fun t _ => g t))
  obtain ⟨b,o⟩ := y
  have e : (b.val:ℤ)=p := by
    rcases lt_trichotomy (b.val:ℤ) p with t|t|t
    · exact (o (u.1 b t.not_ge)).elim
    · exact t
    exact (o (u.2 b (by omega))).elim
  have := b.isLt
  omega

include h v in
theorem support (j : ℕ) (p : ℤ) {x : V₀} (t : x∈types T i γ Z j p) (b : x∉base T i Z j) :
    T.a i≤p ∧ p≤T.a i+T.n i := by
  obtain ⟨m,n⟩ := prepare T D h C G Y Q a ha Z v
  have u : Monotone (W D C G Y T Q) := (BoundaryConnection.graded T D h C G.toGerm Q).2.1
  obtain ⟨r',B',x',g,y⟩ := SchmidCoordinates.verified.frame u m i
  let k' := SchmidGeometric.N T D C G Y Q i B'
  have e' : SchmidCoordinates.Lefschetz k' x' := y.smul turn Exponential.turn_ne_zero
  obtain ⟨S',s'⟩ := SchmidPure.rescaled (SchmidGeometric.deck T D h C G Y Q i B')
    e' (SchmidGeometric.nil T D h C G Y Q i B') (SchmidDisc.flags T D h C G Y Q a ha i B' n)
  have f := reindex T D h C G Y Q a ha i B' Z v g j p t
  rw [← SchmidPrimitive.same Complex.I Complex.I_ne_zero] at f
  have q := SchmidPrimitive.locus_mem (e'.smul _ Complex.I_ne_zero).drops s' f
  have z' := SchmidPrimitive.regular s'.orbit q
  let w' := chart T D C G Y Q i B' x
  have m' := PrimitiveBetti.decomposition T D h i j (SaitoNearby.canonical T D h C G Y Q a ha v).2
  have f' : x∈primitive T i γ Z j := (le_iSup (types T i γ Z j) p).trans_eq m'.types t
  have o := index T D h C G Y Q i B' Z g (a.source ▸ ha 0) j f'.1
  have r₀ : SchmidScale.head x' j *ᵥ w'≠0 := mt (SchmidScale.lower _ _ _ o.1).mp (mt o.2.mp b)
  have z₀ : NormedSpace.exp (SchmidScale.initial x' (Complex.I • k')) *ᵥ (SchmidScale.head x' j *ᵥ w')≠0 :=
    fun d' => r₀ (mulVec_injective_of_isUnit (isUnit_exp _) (d'.trans (mulVec_zero _).symm))
  obtain ⟨l',u'⟩ := in_range z' z₀
  omega


end SharpPeriods.PrimitiveDisc
