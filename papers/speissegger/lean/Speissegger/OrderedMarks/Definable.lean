module

public import Speissegger.OrderedMarks.Chain
public import Speissegger.Recovery.GlobalWitness

@[expose] public section

/-! # Testing bounded chains with a finite list of marks -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.OrderedMarks

set_option autoImplicit false

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Set Atom} {m k : ℕ}

theorem all_marks {P : Fin m → E → Prop} (h : ∀ i, Definable L {z | P i z}) :
    Definable L {z | ∀ i, P i z} := by
  rw [ofPred_forall]
  exact Definable.finite_iInter h

theorem equal_values {x y : E → F} (hx : DefMap L univ x) (hy : DefMap L univ y) :
    Definable L {z | x z = y z} := by
  simpa only [mem_singleton_iff,sub_eq_zero] using (hx.sub hy).test .origin

theorem read_value {p : E → Fin m → F} (hp : DefMap L univ p) (i : Fin m) :
    DefMap L univ (fun z => p z i) :=
  hp.map (DefMap.linear (ContinuousLinearMap.proj i : (Fin m → F) →L[ℝ] F))

variable {V : A × Plane → Plane} {H W : Set (A × Plane)}
  {a : E → A} {x y : E → Plane} {p : Fin m → E → Plane}

theorem witnesses (hV : Recovery.MonotoneFamily L V) (hH : Definable L H)
    (ha : DefMap L univ a) (hx : DefMap L univ x) (hy : DefMap L univ y)
    (hp : ∀ i, DefMap L univ (p i)) :
    Definable L {z | Witness (fun w => V (a z,w)) (sliceAt H (a z))
      k m (x z) (y z) (fun i => p i z)} := by
  have hk := Recovery.global_chains hV hH k
  induction m generalizing x with
  | zero => exact (ha.pair (hx.pair hy)).test hk
  | succ m ih =>
    have htail (i : Fin m) := hp i.succ
    have h₀ := (equal_values (hp 0) hx).inter (ih hx htail)
    have h₁ := (all_marks fun i => equal_values (hp i) hy).inter ((ha.pair (hx.pair hy)).test hk)
    have hj := ((ha.pair (hp 0)).test hH).inter
      (((ha.pair (hx.pair (hp 0))).test hk).inter (ih (hp 0) htail))
    exact h₀.union (h₁.union hj)

abbrev Data (A E : Type) (m : ℕ) := (A × E × E) × (Fin m → E)

def tests (V : A × Plane → Plane) (H : Set (A × Plane)) (k m : ℕ) : Set (Data A Plane m) :=
  {z | Witness (fun w => V (z.1.1,w)) (sliceAt H z.1.1) k m z.1.2.1 z.1.2.2 z.2}

theorem definable_tests (hV : Recovery.MonotoneFamily L V) (hH : Definable L H) (k m : ℕ) :
    Definable L (tests V H k m) := by
  let p := DefMap.var (T := L) (X := Data A Plane m)
  exact witnesses hV hH p.fst.fst p.fst.snd.fst p.fst.snd.snd (read_value p.snd)

end Speissegger.OrderedMarks
