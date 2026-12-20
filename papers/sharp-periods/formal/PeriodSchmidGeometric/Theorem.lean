module

public import PeriodSchmidGeometric.Travel

@[expose] public section

/-!
# Unipotent geometry of the actual period map and its conjugate
-/

noncomputable section

namespace SharpPeriods.SchmidGeometric

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

variable (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r)

open SchmidPure (height)
open SchmidScale (travel)
structure Result (z : ℂ) : Prop where
  nil : IsNilpotent (N T D C G Y Q i B)
  deck : SchmidPure.Deck (pure T D h C G Y Q i B) (N T D C G Y Q i B)
  top : ∀ (p : ℤ) (t : ℝ),1≤t → ∀ v∈high T D C G Y Q i,
    v∈BoundaryMixed.actual D C G.toGerm Q (T.G (T.a i+p)) (parameter c e (height t)) →
    travel t (Z T D C G Y Q i B) (offset c e) *ᵥ B.q v∈(U T D h C G Y Q i B t).top p
  bottom : ∀ (p : ℤ) (t : ℝ),1≤t → ∀ v∈high T D C G Y Q i,
    v∈BoundaryMixed.actual D C G.toGerm Q (T.G (k i.val+1-(T.a i+p))) (parameter c e (height t)) →
    travel t (-Z T D C G Y Q i B) (star (offset c e)) *ᵥ B.q (bar D C G Y z v)∈(U T D h C G Y Q i B t).bottom p

include a ha in
theorem result : Result T D h C G Y Q i B z := by
  have hz : 0<z.im := by simpa using ha 0
  exact ⟨nil T D h C G Y Q i B,deck T D h C G Y Q i B,
    fun p _ ht _ u => first T D h C G Y Q i B ht p u,
    fun p _ ht _ u => second T D h C G Y Q a ha i B ht p u hz⟩

def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (_ : upper a)
  (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r),Result T D h C G Y Q i B z

theorem verified : Claims := @result


end SharpPeriods.SchmidGeometric
