module

public import PeriodHodgeSystem.FlatWeights
public import PeriodHodge.Monodromy

@[expose] public section

/-!
# From intrinsic filtrations to the period map on a weight quotient
-/

noncomputable section

open Set Filter Matrix Module SharpPeriods.Exponential
open scoped Topology

namespace SharpPeriods.Hodge

open scoped Classical ComplexOrder Matrix.Norms.Operator

namespace CoverFrame

variable {X : Type*} {V : X → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  {l r : ℕ} {M : Mat r}

variable (Y : CoverFrame V M) (L : ∀ x, Filtered (V x) l)

/-- Flatness is tested only on sections of the current weight step. -/
def FlatForms : Prop := ∀ i z, z ∈ upper → ∀ v w,
  Y.b z v ∈ (L _).W i.succ → Y.b z w ∈ (L _).W i.succ →
    ∀ᶠ t in 𝓝 z, (L _).form i (Y.b t v) (Y.b t w) = (L _).form i (Y.b z v) (Y.b z w)

/-- The analytic condition is local in a flat frame on the quotient. -/
def HorizontalSteps (n : Fin l → ℕ) : Prop := ∀ i z, z ∈ upper → ∀ j ≤ n i,
  HolomorphicStep (fun k w v => Y.lift L i w v ∈ (L _).step i k) j z

structure Variation (n : Fin l → ℕ) : Prop where
  weights : Y.FlatWeights L
  forms : Y.FlatForms L
  polar : ∀ z ∈ upper, (L (Y.p z)).Polarizable n
  steps : Y.HorizontalSteps L n

namespace Variation

variable {Y L} {n : Fin l → ℕ} (D : Y.Variation L n) (i : Fin l) {z : ℂ}

def fiber (hz : z ∈ upper) : (L _).Presentation i (n i) (Y.lift L i z) :=
  (D.polar z hz i _ _ (Y.adapted D.weights hz i)).some

def Q := (D.fiber i i_upper).Q

def P (j : ℕ) (z : ℂ) := if h : z ∈ upper then (D.fiber i h).P j else 0

theorem inner_eq (hz : z ∈ upper) (v w : Vec ((Y.weights L).dim i)) :
    gram (D.Q i) v w = (L _).form i (Y.lift L i z v) (Y.lift L i z w) := by
  rw [Q, Filtered.Presentation.pairing]
  let S := (Y.weights L).columns i
  exact constant_on_upper (f := fun t => (L _).form i (Y.b t (S v)) (Y.b t (S w)))
    (fun t ht => D.forms i t ht (S v) (S w)
      ((Y.adapted D.weights ht i).mem v) ((Y.adapted D.weights ht i).mem w)) i_upper hz

theorem gram_eq (hz : z ∈ upper) : D.Q i = (D.fiber i hz).Q :=
  gram_ext fun v w => (D.inner_eq i hz v w).trans ((D.fiber i hz).pairing v w).symm

theorem polarized (hz : z ∈ upper) : Polarized (n i) (D.Q i) (fun j => D.P i j z) := by
  rw [D.gram_eq i hz]
  simpa only [P, dite_eq_left hz] using (D.fiber i hz).polarized

theorem space (hz : z ∈ upper) {j : ℕ} (hj : j ≤ n i + 1) (v : Vec ((Y.weights L).dim i)) :
    D.P i j z *ᵥ v = v ↔ Y.lift L i z v ∈ (L _).step i j := by
  rw [P, dite_eq_left hz]
  exact (D.fiber i hz).space j hj v

def pure : Pure upper ((Y.weights L).dim i) (n i) where
  isOpen := open_upper
  Q := D.Q i
  unit := (D.fiber i i_upper).unit
  herm := (D.fiber i i_upper).herm
  P := D.P i
  polarized _ hz := D.polarized i hz
  horizontal z hz j hj := by
    apply (D.steps i z hz j hj).transverse (fun v => (D.space i hz (by omega) v).mpr)
    filter_upwards [open_upper.mem_nhds hz] with w hw
    exact ⟨(D.polarized i hw).nested _ _ le_rfl (by omega), D.space i hw (by omega)⟩

theorem isometry : ((Y.action D.weights).graded i)ᴴ * D.Q i * (Y.action D.weights).graded i = D.Q i := by
  apply gram_ext
  intro v w
  rw [gram_conj, D.inner_eq i (shift_upper i_upper), D.inner_eq i i_upper]
  exact (Y.form_shift D.weights i_upper i v w).symm

theorem deck (hz : z ∈ upper) (j : ℕ) (hj : j ≤ n i) :
    (Y.action D.weights).graded i * D.P i j z = D.P i j (z+1) * (Y.action D.weights).graded i := by
  have h₁ := D.polarized i hz
  have h₂ := D.polarized i (shift_upper hz)
  have hj' := hj.trans (Nat.le_succ (n i))
  apply intertwine (D.pure i).unit (D.isometry i) (h₁.orth j hj') (h₂.orth j hj')
    (h₁.nested j j le_rfl hj') (h₂.nested j j le_rfl hj')
  intro v
  rw [D.space i hz hj', D.space i (shift_upper hz) hj']
  exact Y.step_shift D.weights hz i j v

def graded : GradedPolarized M l where
  weights := Y.weights L
  action := Y.action D.weights
  depth := n
  pure := D.pure
  isometry := D.isometry
  equivariant i _ h j hj := D.deck i h j hj

end Variation

end CoverFrame

end SharpPeriods.Hodge
