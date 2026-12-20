module

public import PeriodSaitoCurve.Canonical

@[expose] public section

/-!
# An intrinsic boundary test on all meromorphic discs and algebraic arcs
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

def DirectTest := ∀ (J : Chart D.image.M) (t : ℝ) (g : CurveTest.Arc J.ring t),∃! L,Open T D h J g.germ L
def ImageTest := ∀ (J : Chart D.image.M) (t : ℝ) (g : CurveTest.Arc J.ring t),∃! L,Image T D h J g.germ L

include h
theorem arcs : (BoundaryMixed.Both T D ↔ DirectTest T D h) ∧ (BoundaryMixed.Both T D ↔ ImageTest T D h) := by
  have p := BoundaryNearby.test T D h
  exact ⟨p.trans (forall_congr' fun J => forall_congr' fun _ => forall_congr' fun g => (criterion T D h J g.germ).1),
    p.trans (forall_congr' fun J => forall_congr' fun _ => forall_congr' fun g => (criterion T D h J g.germ).2)⟩

theorem disc (G : Germ C.ring) {c : ℝ} (f : C(punctured c,Schemes.Point S)) (v : Near f C.U G) :
    (BoundaryMixed.Passes T D f ↔ ∃! L,Open T D h C G.germ L) ∧
    (BoundaryMixed.Passes T D f ↔ ∃! L,Image T D h C G.germ L) := by
  obtain ⟨a,m⟩ := BoundaryNearby.disc T D h C G f v
  obtain ⟨e,j⟩ := criterion T D h C G.germ
  exact ⟨(and_congr a m).trans e,(and_congr a m).trans j⟩

theorem limit (c : ℝ) (G : BoundaryTransport.Tube C.ring c) (Y : BoundaryMixed.Solution D C G.toGerm c)
    {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
    {z : ℂ} (a : Path z (z+1)) (ha : RelativeBetti.Monodromy.upper a) {t : ℝ} (f : C(punctured t,Schemes.Point S))
    (v : Near f C.U G.toGerm) :
    (∃! L,Open T D h C G.toGerm.germ L) ↔ ∃! Z,SaitoNearby.Gluing T D C G Y Q a ha Z :=
  (disc T D h C G.toGerm f v).1.symm.trans (SaitoNearby.verified T D h C G Y Q a ha f v)


end SharpPeriods.SaitoCurve
