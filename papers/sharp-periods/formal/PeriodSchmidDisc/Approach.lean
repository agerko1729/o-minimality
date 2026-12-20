module

public import PeriodSchmidDisc.Lifts

@[expose] public section

/-!
# Rapid lifts along the ray for both limiting flags
-/

noncomputable section

namespace SharpPeriods.SchmidDisc

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open SchmidGeometric (Frame bar low high)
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


open SchmidScale (Fast Approaches)
open SchmidGeometric (Z U offset)
theorem real_map {s r : ℕ} {x : ℝ → Vec s} {v : Vec s} (t : Fast x v) (f : Vec s →ₗ[ℝ] Vec r) :
    Fast (f ∘ x) (f v) := by
  intro a
  have p := (f.continuous_of_finiteDimensional.tendsto 0).comp (t a)
  simpa only [Function.comp_def,Complex.coe_smul,map_smul,map_sub,map_zero] using p

def realBar (z : ℂ) : Vec C.r →ₗ[ℝ] Vec C.r where
  toFun := bar D C G Y z
  map_add' := map_add _
  map_smul' a x := by
    rw [← Complex.coe_smul,LinearMap.map_smulₛₗ,Complex.conj_ofReal,Complex.coe_smul]
    rfl
variable (i : Fin l) {r : ℕ} (B : Frame T D C G Y Q i r)

abbrev first (p : ℤ) := B.layer (F T D C G Y Q (T.a i+p))
abbrev second (z : ℂ) (p : ℤ) := B.layer (Gbar T D C G Y Q z (k i.val+1-(T.a i+p)))

variable (n : BoundaryMixed.NoJump T D C G.toGerm Q)
include h n
theorem upper_lift (p : ℤ) : Approaches (Z T D C G Y Q i B) (offset c e)
    (fun t => (U T D h C G Y Q i B t).top p) (first T D C G Y Q i B p) := by
  rintro _ ⟨v,⟨hv,f⟩,rfl⟩
  obtain ⟨x,t,g⟩ := approach T D h C G Y Q n _ _ hv f
  refine ⟨B.q ∘ x,real_map t (B.q.restrictScalars ℝ),?_⟩
  filter_upwards [g,eventually_ge_atTop (1:ℝ)] with s hs u
  exact SchmidGeometric.first T D h C G Y Q i B u p hs.1 hs.2

include a ha
theorem lower_lift (p : ℤ) : Approaches (-Z T D C G Y Q i B) (star (offset c e))
    (fun t => (U T D h C G Y Q i B t).bottom p) (second T D C G Y Q i B z p) := by
  rintro _ ⟨v,⟨hv,f⟩,rfl⟩
  have hz : 0<z.im := by simpa using ha 0
  obtain ⟨x,t,g⟩ := approach T D h C G Y Q n _ _ (SchmidGeometric.real_weight T D h C G Y Q hz _ hv) f
  refine ⟨fun s => B.q (bar D C G Y z (x s)),?_,?_⟩
  · have p := real_map (real_map t (realBar D C G Y z)) (B.q.restrictScalars ℝ)
    change Fast _ (B.q (bar D C G Y z (bar D C G Y z v))) at p
    rwa [SchmidGeometric.invol] at p
  filter_upwards [g,eventually_ge_atTop (1:ℝ)] with s hs u
  exact SchmidGeometric.second T D h C G Y Q a ha i B u p hs.1 hz hs.2


end SharpPeriods.SchmidDisc
