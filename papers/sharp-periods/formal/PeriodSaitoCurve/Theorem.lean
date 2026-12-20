module

public import PeriodSaitoCurve.Disc

@[expose] public section

/-!
# Canonical weights and admissibility on the original disc for any accepted system
-/

noncomputable section

namespace SharpPeriods.SaitoCurve

open Set Function AlgebraicGeometry AlgebraicBundle GeometricPeriods
open BoundaryMixed (matrix flagW flagF)
open BoundaryNearby (regular WG monodromy Passes RelativeAt centers)
open CurveTest.DiscGerm (O K)
open KashiwaraWeights (steps Chain)
open BoundaryV (Gr induced backward forward V higher)
open SaitoVanishing (direct intermediate Input Filtered Minimal Joint Compatible)
open scoped Schemes Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (b : C.ring →ₐ[ℂ] K)
local notation "A" => BoundaryMixed.matrix D C b
local notation "s" => BoundaryNearby.regular D C b
local notation "w" => flagW T D C b
local notation "F" => flagF T D C b
local notation "u" => BoundaryFiltered.hodge T D h C b


open RelativeBetti.DiscMonodromy (Near Germ)
open RelativeBetti.Monodromy (punctured)
open BoundaryTransport (Tube)
open BoundaryMixed (Solution)
open RelativeBetti.Monodromy (upper)

structure Result : Prop where
  openImage : ∀ L,Open T D h C b L ↔ Passes T D C b ∧ L=star T D C b
  intermediate : ∀ L,Image T D h C b L ↔ Passes T D C b ∧ L=middle T D C b
  intrinsic : Passes T D C b → SaitoVanishing.Result s (W T D C b) (M T D C b (0+1))
  strict : ∀ L B,BoundaryFiltered.Cut A B → Admissible T D h C b L B → Joint u B L ∧
    ∀ α,0<α → ∀ N,Relative D C b L α N ↔ N=M T D C b α

theorem result : Result T D h C b :=
  ⟨open_iff T D h C b,image_iff T D h C b,fun v => (input T D h C b v).result,all T D h C b⟩

structure Claims : Prop where
  weights : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D),
    (∀ (C : Chart D.image.M) (b : C.ring →ₐ[ℂ] K),Result T D h C b) ∧
    (BoundaryMixed.Both T D ↔ DirectTest T D h) ∧ (BoundaryMixed.Both T D ↔ ImageTest T D h)
  disc : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
    (C : Chart D.image.M) (G : Germ C.ring) {c : ℝ} (f : C(punctured c,Schemes.Point S)), Near f C.U G →
    (BoundaryMixed.Passes T D f ↔ ∃! L,Open T D h C G.germ L) ∧
    (BoundaryMixed.Passes T D f ↔ ∃! L,Image T D h C G.germ L)
  limit : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
    (C : Chart D.image.M) (c : ℝ) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
    {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (f : C(punctured b,Schemes.Point S)), Near f C.U G.toGerm →
    ((∃! L,Open T D h C G.toGerm.germ L) ↔ ∃! Z,SaitoNearby.Gluing T D C G Y Q a ha Z)

theorem verified : Claims := ⟨fun T D h => ⟨result T D h,arcs T D h⟩,@disc,@limit⟩


end SharpPeriods.SaitoCurve
