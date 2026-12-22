module

public import Speissegger.Recovery.Stretch

@[expose] public section

/-! # Graph formulas for the bounded coordinate and its speed -/

noncomputable section
open Set Dulac Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Recovery

set_option autoImplicit false

variable {L : Set Atom} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] {f g : X → ℝ} {R : ℝ}

theorem quotient_definable (hf : DefMap L univ f) (hg : DefMap L univ g)
    (hne : ∀ x, g x ≠ 0) : DefMap L univ (fun x => f x / g x) := by
  let p := DefMap.var (T := L) (X := X × ℝ)
  have hd := ((p.snd.smul (p.fst.map hg)).sub (p.fst.map hf)).test .origin
  have he : graphOn univ (fun x => f x / g x) = {z : X × ℝ | z.2*g z.1-f z.1 = 0} := by
    ext ⟨x,y⟩
    simp only [DulacOmin.graphOn,mem_ofPred_eq,mem_univ,true_and,sub_eq_zero]
    rw [eq_comm,eq_div_iff (hne x)]
  rw [DefMap,he]
  exact hd

theorem den_definable (hR : 1 < R) : DefMap L univ (den R) := by
  let p := DefMap.var (T := L) (X := ℝ × ℝ)
  have hd := ((p.snd.smul p.snd).sub
    ((DefMap.const (R^2-1)).add (p.fst.smul p.fst))).test .origin
  have he : graphOn univ (den R) =
      {z : ℝ × ℝ | 0 < z.2 ∧ z.2*z.2-(R^2-1+z.1*z.1) = 0} := by
    ext ⟨x,y⟩
    simp only [DulacOmin.graphOn,mem_ofPred_eq,mem_univ,true_and,sub_eq_zero]
    constructor
    · rintro rfl
      exact ⟨den_pos hR _,by rw [← pow_two,den_sq hR]⟩
    rintro ⟨hy,hs⟩
    nlinarith [den_pos hR x,den_sq hR x]
  rw [DefMap,he]
  exact (p.snd.test .positive).inter hd

theorem squash_definable (hR : 1 < R) : DefMap L univ (squash R) :=
  quotient_definable ((DefMap.const R).smul DefMap.var) (den_definable hR)
    (fun x => (den_pos hR x).ne')

theorem speed_definable (hR : 1 < R) : DefMap L univ (speed R) := by
  have hd := den_definable (L := L) hR
  have h : DefMap L univ (fun x => (den R x)^3) :=
    ((hd.smul hd).smul hd).congr (fun _ _ => by simp only [smul_eq_mul]; ring)
  exact quotient_definable (DefMap.const (R*(R^2-1))) h (fun x => pow_ne_zero _ (den_pos hR x).ne')

end Speissegger.Recovery
