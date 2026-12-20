module

public import PeriodPuncturePeriods.Annulus

@[expose] public section

/-!
# The winding matrix of the distinguished circles
-/

noncomputable section

namespace SharpPeriods.PuncturePeriods

open Set Function unitInterval PathCocycles MarkedLine
open scoped Topology
set_option autoImplicit false

variable {n : ℕ} {a : Fin n → ℂ} {G : Type} [AddCommGroup G]


def pole (a : Fin n → ℂ) (i : Fin n) : C(Line a,ℂ) :=
  ⟨fun z => z.val-a i,continuous_subtype_val.sub continuous_const⟩

theorem pole_ne (a : Fin n → ℂ) (i : Fin n) (z : Line a) : pole a i z≠0 :=
  sub_ne_zero.mpr (z.2 i)

namespace Radius
variable {i : Fin n} (s : Radius a i)

theorem around : dlog (pole a i) s.loop=turn := by
  let v : Arc ℂ := ⟨fun t => Complex.log s.r+(t.val:ℂ)*turn,by fun_prop⟩
  have h : Logs ((pole a i).comp s.loop) v := by
    intro t
    change Complex.exp (Complex.log s.r+(t.val:ℂ)*turn)=a i+(s.r:ℂ)*phase t-a i
    rw [Complex.exp_add,Complex.exp_log (by exact_mod_cast s.positive.ne'),add_sub_cancel_left]
    rfl
  rw [dlog,h.increment_eq]
  simp [v]

theorem away {j : Fin n} (b : j≠i) : dlog (pole a j) s.loop=0 := by
  let U := Metric.ball (a i) (dist (a j) (a i))
  let _ : ContractibleSpace U := (convex_ball _ _).contractibleSpace
    ⟨a i,Metric.mem_ball_self (s.positive.trans (s.bound j b))⟩
  let f : C(U,ℂ) := ⟨fun x => x.val-a j,continuous_subtype_val.sub continuous_const⟩
  have u : ∀ z,f z≠0 := by
    intro z hz
    have e : z.val=a j := sub_eq_zero.mp hz
    have g : dist z.val (a i)<dist (a j) (a i) := z.property
    rw [e] at g
    exact lt_irrefl _ g
  obtain ⟨v,hv⟩ := logs f u
  have e (t) : (s.loop t).val∈U := (s.distance t).trans_lt (s.bound j b)
  let p : Arc U := ⟨fun t => ⟨(s.loop t).val,e t⟩,(continuous_subtype_val.comp s.loop.continuous).subtype_mk _⟩
  have q : p 1=p 0 := Subtype.ext (congrArg (fun x : Line a => x.val) s.returns)
  change dlog f p=0
  rw [hv.primitive p,q,sub_self]

theorem value (j : Fin n) : dlog (pole a j) s.loop = if j=i then turn else 0 := by
  split
  · rename_i e
    rw [e,s.around]
  rename_i e
  exact s.away e

end Radius


end SharpPeriods.PuncturePeriods
