module

public import Speissegger.Subanalytic.Approx.Rescale
public import Speissegger.Subanalytic.Approx.Active

/-!
# Descent by the order in the state

Every evaluation of an analytic kernel is a base multiplier times
an analytic unit after finitely many affine changes of the state.
The vanishing case uses the zero base multiplier.
-/

@[expose] public section
noncomputable section
open Set Filter Function Topology
namespace Speissegger.Subanalytic

variable {X : Type} {p : Place X} {K : Algebra p} {v f g : X → ℝ}

namespace Approx
open Hilbert16.Interior


lemma represented_unit (D : Coordinate K v) (A : Kernel K D.y) (ha : A.value ≠ 0) :
    Represented K v (A.eval D.z) :=
  ⟨⟨D,A,fun _ => 1,K.const 1,ha,.of_forall fun _ => (one_mul _).symm⟩⟩

theorem resolve_order (h : Approximable K v) (k : ℕ) :
    ∀ (D : Coordinate K v) (A : Kernel K D.y),
      Descent.Order A.F A.q D.y k → Represented K v (A.eval D.z) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D A ho
    by_cases hk : k = 0
    · have ha := ho.active
      rw [hk,Descent.jet_zero] at ha
      exact represented_unit D A ha
    let T := (Kernel.recenter D A ho (Nat.pos_of_ne_zero hk)).some
    let P := (T.C.balance h T.limit T.hc T.small).some
    let B := P.kernel T.T T.hc
    have hf := P.frozen T.T T.hc
    have hunit : Represented K v (B.eval P.C.z) := by
      by_cases hd : P.d = 0
      · have hy : P.C.y ≠ 0 := P.active.resolve_right (not_not.mpr hd)
        have he : B.value = P.C.y ^ k * T.T.value := by
          change B.frozen P.C.y = _
          rw [hf,hd]
          simp [Descent.poly]
        exact represented_unit P.C B (he.symm ▸ mul_ne_zero (pow_ne_zero _ hy) T.unit)
      have hp := fun i hi => P.zero i (T.penultimate i hi)
      obtain ⟨j,hj,hj'⟩ := Descent.order_drop (F := B.F) (p := B.q) (v := P.C.y)
        (.of_eq hf) hd hp T.unit
      exact ih j hj P.C B hj'
    refine (hunit.gain (K.pow P.hr k)).congr ?_
    filter_upwards [T.identity,P.expansion T.T T.hc] with x hx he
    exact (hx.trans he).symm

theorem Kernel.resolve (D : Coordinate K v) (A : Kernel K D.y) (h : Approximable K v) :
    Represented K v (A.eval D.z) := by
  rcases Kernel.normalize D A with hz | ⟨d,B,hd,hB,he⟩
  · exact (Represented.base h (K.const 0)).congr hz.symm
  obtain ⟨j,hj⟩ := Descent.exists_order B.analytic hB
  exact ((resolve_order h j D B hj).gain hd).congr (he.mono fun _ h => h.symm)

end Approx
end Speissegger.Subanalytic
