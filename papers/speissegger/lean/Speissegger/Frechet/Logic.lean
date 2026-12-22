module

public import Speissegger.Frechet.Obstacles

@[expose] public section

/-! # First-order cone inequalities -/

noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Frechet

variable {T : Set Atom} {A P : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem def_le {f g : P → ℝ} (hf : DefMap T univ f) (hg : DefMap T univ g) :
    Definable T {p | f p ≤ g p} := by
  have he : {p | f p ≤ g p} = {p | g p < f p}ᶜ := by ext; simp
  rw [he]
  exact (hg.less hf).compl

theorem def_eq {f g : P → A} (hf : DefMap T univ f) (hg : DefMap T univ g) :
    Definable T {p | f p = g p} := by
  simpa only [mem_singleton_iff,sub_eq_zero] using (hf.sub hg).test Definable.origin

theorem def_pinned {S : Set (A × Pair)} (hS : Definable T S)
    {p : P → A} {y : P → Pair} {d : P → ℝ}
    (hp : DefMap T univ p) (hy : DefMap T univ y) (hd : DefMap T univ d) :
    Definable T {z | y z ∈ pinned (sliceAt S (p z)) (d z)} := by
  have he : {z | y z ∈ pinned (sliceAt S (p z)) (d z)} =
      {z | y z = (0,0) ∨ y z = (1,1)} ∪ {z | (p z,(y z).1,(y z).2-d z) ∈ S} := by
    apply Set.ext
    intro z
    change ((y z = (0,0) ∨ y z = (1,1)) ∨ ∃ a ∈ sliceAt S (p z), shift a (d z) = y z) ↔
      ((y z = (0,0) ∨ y z = (1,1)) ∨ (p z,(y z).1,(y z).2-d z) ∈ S)
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨a,ha,he⟩
      simp only [← he,shift,add_sub_cancel_right]
      exact ha
    intro h
    exact ⟨((y z).1,(y z).2-d z),h,by simp [shift]⟩
  rw [he]
  exact ((def_eq hy (DefMap.const (0,0))).union (def_eq hy (DefMap.const (1,1)))).union
    ((hp.pair (hy.fst.pair (hy.snd.sub hd))).test hS)

theorem def_cone {f g : P → Pair} {l M : P → ℝ}
    (hf : DefMap T univ f) (hg : DefMap T univ g) (hl : DefMap T univ l) (hM : DefMap T univ M) :
    Definable T {p | cone (l p) (M p) (g p).1 (f p) ≤ (g p).2} := by
  let X := hg.fst.sub hf.fst
  let Y := hg.snd.sub hf.snd
  have he : {p | cone (l p) (M p) (g p).1 (f p) ≤ (g p).2} =
      {p | l p * ((g p).1-(f p).1) ≤ (g p).2-(f p).2 ∨
           M p * ((g p).1-(f p).1) ≤ (g p).2-(f p).2} := by
    ext z
    simp only [mem_ofPred_eq,cone,← le_sub_iff_add_le',min_le_iff]
  rw [he]
  exact (def_le (hl.smul X) Y).union (def_le (hM.smul X) Y)

abbrev Parameters (A : Type) := A × (ℝ × ℝ × ℝ)

theorem def_compatible {L U : Set (A × Pair)} (hL : Definable T L) (hU : Definable T U) :
    Definable T {p : Parameters A | Compatible (pinned (sliceAt L p.1) p.2.1)
      (pinned (sliceAt U p.1) (-p.2.1)) p.2.2.1 p.2.2.2} := by
  let z := DefMap.var (T := T) (X := (Parameters A × Pair) × Pair)
  let p := z.fst.fst
  have hd : DefMap T univ (fun z : (Parameters A × Pair) × Pair => -z.1.1.2.1) :=
    ((DefMap.const (0:ℝ)).sub p.snd.fst).congr (fun _ _ => zero_sub _)
  have hu := def_pinned hU p.fst z.snd hd
  have hc := def_cone z.fst.snd z.snd p.snd.snd.fst p.snd.snd.snd
  let y := DefMap.var (T := T) (X := Parameters A × Pair)
  have hl := def_pinned hL y.fst.fst y.snd y.fst.snd.fst
  exact (hl.imp (hu.imp hc).every).every

theorem def_fits {L U : Set (A × Pair)} (hL : Definable T L) (hU : Definable T U) :
    Definable T {a | Fits (sliceAt L a) (sliceAt U a)} := by
  let z := (DefMap.var (T := T) (X := Parameters A)).snd
  have hd := (DefMap.const (0:ℝ)).less z.fst
  have hl := (DefMap.const (0:ℝ)).less z.snd.fst
  have hsmall := def_le z.snd.fst (DefMap.const 1)
  have hlarge := def_le (DefMap.const 1) z.snd.snd
  have he : {a | Fits (sliceAt L a) (sliceAt U a)} =
      {a | ∃ p : ℝ × ℝ × ℝ, 0 < p.1 ∧ 0 < p.2.1 ∧ p.2.1 ≤ 1 ∧ 1 ≤ p.2.2 ∧
        Compatible (pinned (sliceAt L a) p.1) (pinned (sliceAt U a) (-p.1)) p.2.1 p.2.2} := by
    ext a
    constructor
    · rintro ⟨d,l,M,hd,⟨hl,hs,hr⟩,hc⟩
      exact ⟨(d,l,M),hd,hl,hs,hr,hc⟩
    rintro ⟨⟨d,l,M⟩,hd,hl,hs,hr,hc⟩
    exact ⟨d,l,M,hd,⟨hl,hs,hr⟩,hc⟩
  rw [he]
  exact (hd.inter (hl.inter (hsmall.inter (hlarge.inter (def_compatible hL hU))))).ex

end Speissegger.Frechet
