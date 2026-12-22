module

public import Speissegger.Frechet.Ray
public import Speissegger.Analytic

@[expose] public section

/-! # A chart in which monotone passages are definable -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {B : Set A} {V : A × Plane → Plane} {O : Set Plane}

abbrev field (V : A × Plane → Plane) (a : A) := fun p => V (a,p)
abbrev Lift (V : A × Plane → Plane) := fun w : (A × Ends) × Plane => V (w.1.1,w.2)

structure Rules (V : A × Plane → Plane) (B : Set A) (O : Set Plane) : Prop where
  base : Definable sourceAtoms B
  phase : Definable sourceAtoms O
  analytic : ∀ a ∈ B, AnalyticOnNhd ℝ (field V a) O
  mono : ∀ i : Bool, ∀ U : Set ((A × Ends) × Plane), Definable sourceAtoms U →
    U ⊆ (Prod.fst ⁻¹' B) ×ˢ O → Definable sourceAtoms (Cone.mono (Lift V) U (Geometry.axis i))

theorem polynomial_rules {d : ℕ} (hp : PolynomialFamily d V) (hV : DefMap sourceAtoms univ V) :
    Rules V univ univ := by
  refine ⟨.full,.full,fun a _ => hp.analytic a,fun i U hU _ => ?_⟩
  have hp' : PolynomialFamily d (Lift V) := fun a => hp a.1
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  have hV' : DefMap sourceAtoms univ (Lift V) := (p.fst.fst.pair p.snd).map hV
  have hm : SquarePassage sourceAtoms := squarePassage source_tests source_supply
  cases i
  · exact hm.monoY hp' hV' hU
  exact hm.monoX hp' hV' hU

theorem analytic_rules (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ Metric.closedBall (0 : Plane) 1)) :
    Rules V B (Metric.ball 0 1) := by
  refine ⟨hb,Itinerary.plane_ball _ _,fun a hab p hp => ?_,fun i U hU hs => ?_⟩
  · exact (ha (a,p) ⟨hab,Metric.ball_subset_closedBall hp⟩).comp_of_eq
      (analyticAt_const.prod analyticAt_id) rfl
  obtain ⟨hx,hy⟩ := Analytic.analytic_square_pull hB hb ha DefMap.var.fst hU hs
  cases i
  · exact hy
  exact hx

def domain (B : Set A) (O : Set Plane) : Set (A × Ends) :=
  {w | w.1 ∈ B ∧ w.2.1 ∈ O ∧ w.2.2 ∈ O}

def rays (V : A × Plane → Plane) (B : Set A) (O : Set Plane) (H : Set (A × Plane)) (i : Bool) :
    Set (A × Ends) :=
  {w ∈ domain B O | Ray (field V w.1) (sliceAt H w.1) i w.2.1 w.2.2}

theorem Rules.domain (h : Rules V B O) : Definable sourceAtoms (domain B O) := by
  let p := DefMap.var (T := sourceAtoms) (X := A × Ends)
  exact (p.fst.test h.base).inter ((p.snd.fst.test h.phase).inter (p.snd.snd.test h.phase))

theorem Rules.named_rays (h : Rules V B O) {H : Set (A × Plane)} (hh : Definable sourceAtoms H)
    (hs : ∀ a ∈ B, sliceAt H a ⊆ O) (i : Bool) : Definable sourceAtoms (rays V B O H i) := by
  let H' := {w : (A × Ends) × Plane | w.1 ∈ Frechet.domain B O ∧
    ((w.1.1,w.2) ∈ H ∨ w.2 = w.1.2.1 ∨ w.2 = w.1.2.2)}
  let p := DefMap.var (T := sourceAtoms) (X := (A × Ends) × Plane)
  let q := DefMap.var (T := sourceAtoms) (X := A × Ends)
  have hh' : Definable sourceAtoms H' := (p.fst.test h.domain).inter
    (((p.fst.fst.pair p.snd).test hh).union
      ((plane_eq p.snd p.fst.snd.fst).union (plane_eq p.snd p.fst.snd.snd)))
  have hsub : H' ⊆ (Prod.fst ⁻¹' B) ×ˢ O := by
    rintro ⟨⟨a,x,y⟩,z⟩ ⟨⟨hab,hx,hy⟩,hm⟩
    refine ⟨hab,?_⟩
    rcases hm with h | h | h
    · exact hs a hab h
    · exact h.symm ▸ hx
    exact h.symm ▸ hy
  let M := {w : A × Ends | (w,w.2) ∈ Cone.mono (Lift V) H' (Geometry.axis i)}
  have he : rays V B O H i = Frechet.domain B O ∩ M := by
    refine Set.ext fun w => and_congr_right fun hw => ?_
    rw [ray_iff]
    change _ ↔ Surface.Runs (field V w.1)
      {z | (w ∈ Frechet.domain B O ∧ (z ∈ sliceAt H w.1 ∨ z=w.2.1 ∨ z=w.2.2)) ∧
        Geometry.axis i (V (w.1,z)) ≠ 0} w.2.1 w.2.2
    simp only [hw,true_and]
  rw [he]
  exact h.domain.inter ((q.pair q.snd).test (h.mono i H' hh' hsub))

end Speissegger.Frechet
