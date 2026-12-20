module

public import PeriodRelativeBettiHyper.Prism

@[expose] public section

/-!
# A simplicial prism acts trivially on total singular homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Object

variable {D : Object} (p : D.Hom D)

structure Track where
  step : ∀ n, Fin n → C(D.X n,D.X (n+1))
  zero : ∀ x, p.app 0 x = x
  first : ∀ n x, D.face (n+1) 0 (step (n+1) 0 x) = x
  last : ∀ n x, D.face (n+1) (Fin.last (n+1)) (step (n+1) (Fin.last n) x) = p.app (n+1) x
  left : ∀ n (i j : Fin n), i ≤ j → ∀ x, D.face (n+1) i.castSucc.castSucc (step (n+1) j.succ x) =
    step n j (D.face n i.castSucc x)
  right : ∀ n (i j : Fin n), i ≤ j → ∀ x, D.face (n+1) j.succ.succ (step (n+1) i.castSucc x) =
    step n i (D.face n j.succ x)
  middle : ∀ n (i : Fin n) x, D.face (n+1) i.succ.castSucc (step (n+1) i.succ x) =
    D.face (n+1) i.succ.castSucc (step (n+1) i.castSucc x)

variable {p} (T : Track p)

def Track.op (n : ℕ) : Map (D.rows.row n) (D.rows.row (n+1)) :=
  alternating fun j => send (T.step n j)

theorem Track.cross (i : ℕ) (x : Chains (D.X i)) :
    D.rows.cross T.op i x = x - send (p.app i) x := by
  cases i with
  | zero =>
    change D.rows.step 0 (alternating (fun j => send (T.step 0 j)) x) = _
    rw [alternate_zero,Map.zero,show p.app 0 = ContinuousMap.id _ from ContinuousMap.ext T.zero,send_id]
    exact (sub_self _).symm
  | succ n =>
    let u := D.faces.face (n+1)
    let v := fun i => send (T.step (n+1) i)
    let w := fun i => send (T.step n i)
    let z := D.faces.face n
    change alternating u (alternating v x) + alternating w (alternating z x) = _
    rw [prism_sum n u v w z (fun i j h => send_eq _ _ _ _ (T.left n i j h))
      (fun i j h => send_eq _ _ _ _ (T.right n i j h)) (fun i => send_eq _ _ _ _ (T.middle n i))]
    congr 1
    · exact send_inverse _ _ (T.first n) _
    change send (D.face (n+1) (Fin.last _)) (send (T.step (n+1) (Fin.last n)) x) = _
    rw [← Map.comp_apply,← send_comp,show (D.face (n+1) _).comp (T.step (n+1) _) = p.app _ from
      ContinuousMap.ext (T.last n)]

include T in
theorem Track.bound {k : ℤ} {x : D.chains.V} (hx : x ∈ D.chains.cycles k) :
    x - p.map x ∈ D.chains.bounds k := by
  rw [show x - p.map x = fun i => D.rows.cross T.op i (x i) from funext fun i => (T.cross _ _).symm]
  exact D.rows.raise_cycles T.op hx

theorem retract {E : Object} (f : E.Hom D) (g : D.Hom E)
    (h : ∀ n x, g.app n (f.app n x) = x) (t : Track (f.comp g)) : f.map.Quasi := by
  refine Map.quasi (r := g.map) (fun k x _ => ?_) (fun k x hx => ?_)
  · have he : g.map (f.map x) = x := funext fun i => send_inverse _ _ (h i) _
    rw [he,sub_self]; exact Submodule.zero_mem _
  rw [← Map.comp_apply,← Hom.map_comp]
  exact t.bound hx

end Object

end SharpPeriods.Hyperdescent
