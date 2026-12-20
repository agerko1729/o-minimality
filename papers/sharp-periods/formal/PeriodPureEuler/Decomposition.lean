module

public import PeriodPureEuler.Logarithm

@[expose] public section

/-! # Splitting homogeneous forms into chart forms and logarithmic multiples. -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureEuler
open Koszul DeRham PureTwists
variable {ι : Type} (S : Face ι)

variable (j : ι) (hj : j∈S.val) [LinearOrder ι] [Fintype ι]

theorem functions (z : ambient S 0) : ∃x,inc S 0 x=z.val := by
  refine induction S (P:=fun w => ∃x,inc S 0 x=w) z.val z.prop ⟨0,map_zero _⟩ ?_ ?_
  · rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,map_add _ _ _⟩
  intro v c h
  let b : U S := ⟨c,(chart S _).mp h⟩
  refine ⟨b • symbol ℂ Fin.elim0,?_⟩
  rw [scale,at_inc,pull_symbol,dx,Subsingleton.elim ((U S).val ∘ Fin.elim0) (X S ∘ v)]

omit [LinearOrder ι] [Fintype ι] in
theorem differential (n : ℕ) (i : ι) (x : R S n) :
    Z S j hj • wedge ℂ (X S i) n (inc S n x) =
      inc S (n+1) (wedge ℂ (r S j hj i) n x) +
        logarithm S j hj n (inc S n (r S j hj i • x)) := by
  rw [distribution,push,scale,(logarithm ..).map_smul]
  exact add_comm ..

omit [LinearOrder ι] [Fintype ι] in
theorem differential_log (n : ℕ) (i : ι) (x : R S n) :
    Z S j hj • wedge ℂ (X S i) (n+1) (logarithm S j hj n (inc S n x)) =
      -logarithm S j hj (n+1) (inc S (n+1) (wedge ℂ (r S j hj i) n x)) := by
  rw [distribution,log_log,smul_zero,zero_add,move,push]

theorem step (n : ℕ) (z : ambient S (n+1))
    (t : ∀ (i : ι) (x : ambient S n), ∃u v,
      Z S j hj • wedge ℂ (X S i) n x.val = inc S (n+1) u + logarithm S j hj n (inc S n v)) :
    ∃u v,z.val = inc S (n+1) u + logarithm S j hj n (inc S n v) := by
  refine induction S (P:=fun y => ∃u v,y = inc S (n+1) u + logarithm S j hj n (inc S n v))
    z.val z.prop ⟨0,0,by simp⟩ ?_ ?_
  · rintro _ _ ⟨u,v,rfl⟩ ⟨a,b,rfl⟩
    exact ⟨u+a,v+b,by rw [map_add,map_add,map_add,add_add_add_comm]⟩
  intro w c h
  have k : X S j * c ∈ piece S (-n) := by
    rw [show -(n:ℤ) = 1 + -↑(n+1) by omega]
    exact multiply S (coordinate S j) h
  obtain ⟨u,v,e⟩ := t (w 0) ⟨_,term S (Fin.tail w) k⟩
  refine ⟨u,v,?_⟩
  rw [←e,(wedge ..).map_smul,smul_smul,←mul_assoc,cancel,one_mul,cons,Fin.cons_self_tail]

theorem decompose (n : ℕ) (z : ambient S (n+1)) :
    ∃u v,z.val = inc S (n+1) u + logarithm S j hj n (inc S n v) := by
  induction n with
  | zero =>
    refine step S j hj 0 z fun i x => ?_
    obtain ⟨u,hu⟩ := functions S x
    rw [←hu]
    exact ⟨_,_,differential S j hj 0 i u⟩
  | succ n ih =>
    refine step S j hj (n+1) z fun i x => ?_
    obtain ⟨u,v,e⟩ := ih x
    rw [e,map_add,smul_add,differential,differential_log]
    exact ⟨wedge ℂ (r S j hj i) (n+1) u,r S j hj i • u - wedge ℂ (r S j hj i) n v,by
      rw [map_sub,map_sub,sub_eq_add_neg]
      exact add_assoc ..⟩
end SharpPeriods.PureEuler
