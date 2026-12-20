module

public import PeriodBoundaryConnection
public import PeriodKashiwaraBetti.Theorem
public import PeriodBoundaryTransport

@[expose] public section

/-!
# Griffiths transversality of the specialized Betti filtration
-/

noncomputable section

namespace SharpPeriods.KashiwaraDisc

open Set Function Filter AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)



abbrev point (z : ℂ) := (BoundaryTransport.pull D C G Y).p z
abbrev centers (k : ℕ → ℤ) (i : Fin l) := k i.val

def F (z : ℂ) (p : ℤ) : Submodule ℂ (MixedComparison.V P (point D C G Y z)) :=
  (limit D C G.toGerm Q (T.G p)).map (H D C G Y z).toLinearMap

theorem conclusion : RelativeBetti.Monodromy.Conclusion P (loop D C G Y a ha) :=
  (RelativeBetti.Monodromy.controlled D.image (BoundaryTransport.pull D C G Y) a ha
    (BoundaryTransport.uniform_bound D C G Y)).conclusion

include h
theorem down (z : ℂ) : Antitone (F T D C G Y Q z) :=
  fun _ _ t => Submodule.map_mono ((BoundaryConnection.graded T D h C G.toGerm Q).1 t)

theorem ends (z : ℂ) : (∃ i,F T D C G Y Q z i=⊤) ∧ (∃ i,F T D C G Y Q z i=⊥) := by
  obtain ⟨_,_,⟨i,hi⟩,⟨j,hj⟩,_⟩ := BoundaryConnection.graded T D h C G.toGerm Q
  simp only [comp_apply] at hi hj
  refine ⟨⟨i,?_⟩,⟨j,?_⟩⟩
  · rw [F,hi,Submodule.map_top,LinearMap.range_eq_top.mpr (H D C G Y z).surjective]
  rw [F,hj,Submodule.map_bot]

theorem transverse : KashiwaraLimit.Shift (AdmissibleBetti.NC P (loop D C G Y a ha)) (F T D C G Y Q z) 1 := by
  rintro p _ ⟨x,hx,rfl⟩
  have t := ((BoundaryConnection.extends_flags T D h C G.toGerm Q).1 (p-1)).2
  rw [sub_add_cancel] at t
  exact ⟨_,Submodule.smul_mem _ _ (t hx),(BoundaryTransport.log D C G Y Q a ha x).symm⟩


end SharpPeriods.KashiwaraDisc
