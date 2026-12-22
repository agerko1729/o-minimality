module

public import Speissegger.TwoConjectures
public import Speissegger.Answer.Orientation
public import Speissegger.Answer.Quadratic

/-! # Joint proof independent of the theory of subanalytic parameter families -/

@[expose] public section
noncomputable section
open Set Filter Topology FirstOrder.Language Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Plain
set_option autoImplicit false

private abbrev field := Question.language ∅ (Named.allRelations sourceAtoms)

private theorem interpretation : Interprets sourceAtoms field :=
  Question.interprets (fun _ h => h.elim) (fun _ _ h => h)

private theorem realExpansion : RealExpansion field :=
  ⟨fun c => ⟨.constant c, fun _ => rfl⟩, ⟨.add, fun _ => rfl⟩,
   ⟨.multiply, fun _ => rfl⟩, ⟨.negate, fun _ => rfl⟩, ⟨.less, fun _ => Iff.rfl⟩,
   ⟨.exponential, fun _ => rfl⟩, fun _ a b f h => ⟨.restricted a b f h, fun _ => rfl⟩⟩

private theorem definable {n : ℕ} {S : Set (Fin n → ℝ)} (h : Definable sourceAtoms S) :
    (univ : Set ℝ).Definable field S := by
  let R : field.Relations n := Question.Predicate.named S h
  apply Set.Definable.mono (B := univ) (A := ∅) _ (empty_subset _)
  refine empty_definable_iff.mpr ⟨R.formula Term.var, ?_⟩
  ext v
  simp only [mem_ofPred_eq, Formula.realize_rel, Term.realize_var]
  rfl

private def coord {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private def triple {n : ℕ} (i j k : Fin n) := ((coord i).prod (coord j)).prod (coord k)

private theorem decode {S : Set Point} (h : Defined field S) : Definable sourceAtoms S := by
  let e := triple (n := 3) 0 1 2
  have he : e '' (e ⁻¹' S) = S := by
    ext p
    exact ⟨fun ⟨_, hv, eq⟩ => eq ▸ hv, fun hp => ⟨![p.1.1,p.1.2,p.2], hp, rfl⟩⟩
  rw [← he]
  exact (interpretation.definable h).image e

private theorem germ {f : ℝ → ℝ} (h : ∃ ε > 0, DefMap sourceAtoms (Ioo 0 ε) f) :
    Germ field f := by
  obtain ⟨ε, hε, hf⟩ := h
  exact ⟨ε, hε, definable (hf.graph.pull ((coord (n := 2) 0).prod (coord 1)))⟩

private theorem next_iff {X : Point → Point} (h : AnalyticOnNhd ℝ X sphere)
    {W : Set Point} {C : Set (Set Point)} {p q : Point} :
    Next X W C p q ↔ (p,q) ∈ Sphere.successors X W C := by
  constructor
  · rintro ⟨hp, hq, hn, H, hH, T, hT, γ, hi, hf, ha, hu⟩
    have hw : Sphere.Travel X H p q :=
      ⟨T, γ, ⟨hT, fun t ht => (ha t ht).2.2, fun t ht => (ha t ht).2.1, hu,
        fun t ht => (ha t ht).1⟩, hi, hf⟩
    exact ⟨hp, hq, hn, H, hH, hw.passage⟩
  rintro ⟨hp, hq, hn, H, hH, ha⟩
  obtain ⟨T, γ, ht, hi, hf⟩ := ha.travel (h p ha.1).continuousAt (h q ha.2.1).continuousAt
  exact ⟨hp, hq, hn, H, hH, T, ht.lt, γ, hi, hf,
    fun t h => ⟨ht.surface h, ht.regular t h, ht.deriv t h⟩, ht.inside⟩

private theorem correspondences : Correspondences field := by
  intro X ha ht
  have amb : Question.ambientField X := ⟨ht, X, fun _ _ => rfl, ha⟩
  have hx := amb.intrinsic.intrinsic
  let e := (triple (n := 6) 0 1 2).prod (triple 3 4 5)
  refine ⟨definable (hx.definable.graph.pull e), ?_⟩
  intro W C hw hs hf hc
  have h : Sphere.Sections W C :=
    ⟨decode hw, hs, hf, fun H hh => ⟨(hc H hh).2.1, decode (hc H hh).1, (hc H hh).2.2.2⟩,
     fun H hh => (hc H hh).2.2.1⟩
  refine ⟨?_, fun _ _ _ h₁ h₂ => h.unique hx ((next_iff ha).mp h₁) ((next_iff ha).mp h₂), ?_⟩
  · have eq : {v : Fin 6 → ℝ | Next X W C ((v 0, v 1), v 2) ((v 3, v 4), v 5)} =
        e ⁻¹' Sphere.successors X W C := by
      ext v
      exact next_iff ha
    rw [eq]
    exact definable ((h.successors hx).pull e)
  intro ξ η f b hξ hη hb hinj hlim hstep
  have hg : Sphere.Correspondence f := ⟨X, W, C, ξ, η, b, hx, h, hξ, hη, hb, hinj, hlim,
    hstep.mono (fun _ h => (next_iff ha).mp h)⟩
  exact germ hg.definable

private theorem dulacGerms : DulacGerms field := by
  intro f G a P c C h₀ hs ht hc hp hC Ω hg hr he
  let s : Question.DulacSeries := ⟨a, h₀, hs, ht, P, c, hc, hp⟩
  have hh : Question.Expansion f C G s := ⟨hC, hg, hr, he⟩
  exact germ hh.definable

end Speissegger.Plain

namespace Speissegger

theorem two_conjectures : Plain.TwoConjectures :=
  ⟨Plain.field, inferInstance, Plain.realExpansion, Question.minimal Plain.interpretation,
   Plain.correspondences, Plain.dulacGerms⟩

end Speissegger
