module

public import Speissegger.Frechet.Distance
public import DulacOmin.Source

@[expose] public section

/-!
# Definability of the oriented Fréchet distance

Only joint definability and continuity in the path variable are
needed. The metric on the target may be any definable metric.
-/

noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Frechet

variable {T : Set Atom} {A Y : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

theorem def_interval {f : A → ℝ} (h : DefMap T univ f) : Definable T {a | f a ∈ I} :=
  (def_le (DefMap.const 0) h).inter (def_le h (DefMap.const 1))

theorem def_square {f : A → Pair} (h : DefMap T univ f) : Definable T {a | f a ∈ square} :=
  (def_interval h.fst).inter (def_interval h.snd)

theorem def_prod {D : Set A} {E : Set Y} (hD : Definable T D) (hE : Definable T E) :
    Definable T (D ×ˢ E) :=
  ((DefMap.var (X := A × Y)).fst.test hD).inter (DefMap.var.snd.test hE)

theorem def_abs_lt {f g : A → ℝ} (hf : DefMap T univ f) (hg : DefMap T univ g) :
    Definable T {a | |f a| < g a} := by
  have he : {a | |f a| < g a} = {a | f a < g a ∧ 0 < f a + g a} := by
    ext a
    simp only [mem_ofPred_eq,abs_lt]
    constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith
  rw [he]
  exact (hf.less hg).inter ((DefMap.const 0).less (hf.add hg))

def far (Y : Type) [PseudoMetricSpace Y] : Set (ℝ × Y × Y) := {z | z.1 ≤ dist z.2.1 z.2.2}

theorem far_plane : Definable T (far Pair) := by
  let z := DefMap.var (T := T) (X := ℝ × Pair × Pair)
  have hx := def_abs_lt (z.snd.fst.fst.sub z.snd.snd.fst) z.fst
  have hy := def_abs_lt (z.snd.fst.snd.sub z.snd.snd.snd) z.fst
  convert (hx.inter hy).compl using 1
  ext z
  simp only [mem_compl_iff,mem_inter_iff,mem_ofPred_eq,far,Prod.dist_eq,Real.dist_eq,id_eq,← max_lt_iff,not_lt]

theorem map_distance (hT : Tests T) {D : Set A} (hD : Definable T D)
    (hfar : Definable T (far Y)) {p q : A × ℝ → Y}
    (hp : DefMap T (D ×ˢ I) p) (hq : DefMap T (D ×ˢ I) q)
    (pc : ∀ a ∈ D, ContinuousOn (fun t => p (a,t)) I)
    (qc : ∀ a ∈ D, ContinuousOn (fun t => q (a,t)) I) :
    DefMap T D (fun a => distance (fun t => p (a,t)) (fun t => q (a,t))) := by
  let z := DefMap.var (T := T) (X := (A × ℝ) × Pair)
  let R := {z : (A × ℝ) × Pair | z.1.1 ∈ D ∧ z.2 ∈ square}
  have hR : Definable T R := (z.fst.fst.test hD).inter (def_square z.snd)
  let r := z.restrict hR (subset_univ _)
  have h₀ := hp.comp (r.fst.fst.pair r.snd.fst) (fun _ hx => ⟨hx.1,hx.2.1⟩)
  have h₁ := hq.comp (r.fst.fst.pair r.snd.snd) (fun _ hx => ⟨hx.1,hx.2.2⟩)
  have hm := (r.fst.snd.pair (h₁.pair h₀)).preimage hfar
  refine distance_definable hT hD pc qc hm ?_
  intro a ha ε
  ext w
  change ((a ∈ D ∧ w ∈ square) ∧ _) ↔ (w ∈ square ∧ _)
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨ha,h.1⟩,h.2⟩⟩

theorem planar_distance {D : Set A} (hD : Definable sourceAtoms D)
    {p q : A × ℝ → Pair}
    (hp : DefMap sourceAtoms (D ×ˢ I) p) (hq : DefMap sourceAtoms (D ×ˢ I) q)
    (pc : ∀ a ∈ D, ContinuousOn (fun t => p (a,t)) I)
    (qc : ∀ a ∈ D, ContinuousOn (fun t => q (a,t)) I) :
    DefMap sourceAtoms D (fun a => distance (fun t => p (a,t)) (fun t => q (a,t))) :=
  map_distance source_tests hD far_plane hp hq pc qc

end Speissegger.Frechet
