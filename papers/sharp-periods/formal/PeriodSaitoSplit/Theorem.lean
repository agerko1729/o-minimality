module

public import PeriodSaitoSplit.Stalk
public import PeriodSchmidDisc

@[expose] public section

/-!
# Admissibility of every pointwise rationally split variation on an arbitrary algebraic pair
-/

noncomputable section

namespace SharpPeriods.SaitoSplit

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods
open BoundaryTransport (Tube H W loop)
open BoundaryMixed (weights limit Solution)
open Hodge (Vec)
open MixedComparison (V)
open KashiwaraDisc (point)
open RelativeBetti.Monodromy (upper)
open WeightRetractions (Bundle Preserves Retracts)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)

open DeligneStrata (Structure)
open DeligneSystems (index slot Identifies Realized Admissible)
variable (M : Structure P) (s l' : ℕ)
def At := ∀ (i : Fin (l'+1)) x, WeightRetractions.Split (M x) ((M x).W (slot s l' i))

theorem transfer {R : MixedFlags.System P l' (index s)} (r : Identifies M s l' R) (v : At M s l') :
    Pointwise R := by
  intro i x
  change ∃f, Preserves (P.lattice.carrier x) (fun p => R.G p x) (R.W i x) f
  rw [r.1,r.2.1]
  exact v i x

theorem admissible (v : At M s l') (b : Realized M s l') : Admissible M s l' := by
  obtain ⟨R,r,t⟩ := b
  exact ⟨R,r,fun _ E => ⟨t _ E,pointwise R E (t _ E) (transfer M s l' r v)⟩⟩

structure Claims : Prop where
  system : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}
    (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d),
    MixedFlags.Accepted T D → Pointwise T → BoundaryMixed.Both T D ∧ ∀ (b : ℝ)
      (g : C(RelativeBetti.Monodromy.punctured b,Schemes.Point S)),
        RelativeBetti.DiscMonodromy.Meromorphic g → SchmidDisc.Every T D g
  realized : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (M : Structure P) (s l : ℕ),
    At M s l → Realized M s l → Admissible M s l

theorem verified : Claims := ⟨fun T D h v => ⟨pointwise T D h v,fun b g u =>
  (SchmidDisc.charts T D h g u).2.mp (pointwise T D h v b g u)⟩,@admissible⟩


end SharpPeriods.SaitoSplit
