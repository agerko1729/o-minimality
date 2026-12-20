module

public import PeriodSchmidDisc.Speed

@[expose] public section

/-!
# Constant intersection rank gives holomorphic lifts in the two flags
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


open BoundarySpaces (Sub Realizes Family StableDimension)
open BoundaryLattice (place)
open CurveTest.DiscGerm (K)
open scoped CurveTest CurveTest.DiscGerm

theorem joint {r : ℕ} {A B : Sub K r} {U V : Family r} (f : Realizes A U) (g : Realizes B V)
    (h : StableDimension U V (place.limit A) (place.limit B)) :
    place.limit (A⊓B)=place.limit A⊓place.limit B := by
  have m : Monotone (place.limit : Sub K r → Sub ℂ r) :=
    fun _ _ t => Submodule.map_mono (Submodule.comap_mono t)
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (m inf_le_left) (m inf_le_right)) ?_
  rw [place.rank]
  obtain ⟨_,p,q⟩ := ((f.inf g).rank.and h).exists
  exact p.symm.trans q

theorem lift {r : ℕ} {A : Sub K r} {U : Family r} (f : Realizes A U) {v : Vec r} (h : v∈place.limit A) :
    ∃ x : ℂ → Vec r,AnalyticAt ℂ x 0 ∧ x 0=v ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),x z∈U z := by
  obtain ⟨u,p,q⟩ := h
  exact ⟨BoundarySpaces.hol u,BoundarySpaces.hol_analytic u,(BoundarySpaces.hol_zero u).trans q,
    f.mem p (BoundarySpaces.Reads.hol u)⟩

abbrev F (p : ℤ) := limit D C G.toGerm Q (T.G p)
abbrev Gbar (z : ℂ) (p : ℤ) := (F T D C G Y Q p).comap (bar D C G Y z)

include h
theorem weight {t : ℝ} (u : 1≤t) (j : Fin (l+1)) :
    BoundaryMixed.actual D C G.toGerm Q (T.W j) (ray c e t)=W D C G Y T Q j :=
  (BoundaryTransport.untwisted D C G Y Q (h.parallel j) BoundaryLattice.zero_separate
    (SchmidGeometric.enters (SchmidPure.high u))).trans
  (BoundaryTransport.limit D C G Y Q (h.parallel j) BoundaryLattice.zero_separate (BoundaryMixed.weight T h j)).symm

theorem approach (n : BoundaryMixed.NoJump T D C G.toGerm Q) (j : Fin (l+1)) (p : ℤ)
    {v : Vec C.r} (t : v∈W D C G Y T Q j) (u : v∈F T D C G Y Q p) :
    ∃ x,SchmidScale.Fast x v ∧ ∀ᶠ s in atTop,x s∈W D C G Y T Q j ∧
      x s∈BoundaryMixed.actual D C G.toGerm Q (T.G p) (ray c e s) := by
  have m := BoundaryMixed.realizes_frame D C G.toGerm Q (h.filtered.step p)
  have b := BoundaryMixed.realizes_frame D C G.toGerm Q (BoundaryMixed.weight T h j)
  obtain ⟨x,g,rfl,f⟩ := lift (m.inf b) ((joint m b (n j p)).ge ⟨u,t⟩)
  refine ⟨x ∘ ray c e,fast g,?_⟩
  filter_upwards [(arrives (c := c) (e := e)).eventually f,eventually_ge_atTop (1:ℝ)] with s hs ht
  change x (ray c e s)∈_ ⊓ BoundaryMixed.actual D C G.toGerm Q (T.W j) (ray c e s) at hs
  rw [weight T D h C G Y Q ht] at hs
  exact ⟨hs.2,hs.1⟩


end SharpPeriods.SchmidDisc
