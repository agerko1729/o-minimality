module

public import Speissegger.Limits.Cuts

@[expose] public section

/-!
# Comparing a new parameter against definable values

The values evaluated at the old parameters give a
definable total preorder under the ultrafilter. The
new parameter specifies a cut. Unary traces provide
its restriction to all definable curves.
-/

noncomputable section
open Set Filter Topology Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Limits

set_option autoImplicit false

variable {A E F : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {L : Set Atom}

variable {I : Type} {u : Ultrafilter I}

def Decided (L : Set Atom) (u : Ultrafilter I) (P : I → E → Prop) :=
  Definable L {x | ∀ᶠ i in u, P i x}

namespace Decided

variable {P Q : I → E → Prop}

theorem both (h : Decided L u P) (k : Decided L u Q) : Decided L u (fun i x => P i x ∧ Q i x) := by
  unfold Decided
  simp only [eventually_and]
  exact h.inter k

theorem equivalence (h : Decided L u P) (k : Decided L u Q) :
    Decided L u (fun i x => P i x ↔ Q i x) := by
  unfold Decided
  simp only [iff_iff_implies_and_implies,eventually_and,Ultrafilter.eventually_imp]
  exact (Definable.imp h k).inter (Definable.imp k h)

variable {J : Type} [Finite J] {R : J → I → E → Prop}

theorem all (h : ∀ j, Decided L u (R j)) : Decided L u (fun i x => ∀ j, R j i x) := by
  unfold Decided
  simp only [eventually_all]
  exact named_all h

theorem some (h : ∀ j, Decided L u (R j)) : Decided L u (fun i x => ∃ j, R j i x) := by
  unfold Decided
  simp only [Ultrafilter.eventually_exists_iff]
  exact named_some h

end Decided

def Decides (L : Set Atom) (u : Ultrafilter I) (a : I → A) :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set (A × E)}, Definable L S → Definable L (trace u a S)

namespace Decides

variable {a : I → A} {f : A × E → ℝ}

theorem map (h : Decides L u a) {g : A → E} (hg : DefMap L univ g) : Decides L u (g ∘ a) := by
  intro F _ _ _ S hS
  let p := DefMap.var (T := L) (X := A × F)
  exact h (((p.fst.map hg).pair p.snd).test hS)

theorem order (h : Decides L u a) (hf : DefMap L univ f) :
    OrderTest L (fun x y => ∀ᶠ i in u, f (a i,x) ≤ f (a i,y)) := by
  let p := DefMap.var (T := L) (X := A × E × E)
  have hj := (((p.fst.pair p.snd.snd).map hf).less ((p.fst.pair p.snd.fst).map hf)).compl
  have hj' : Definable L {w : A × E × E | f (w.1,w.2.1) ≤ f (w.1,w.2.2)} := by
    change Definable L {w : A × E × E | ¬ f (w.1,w.2.2) < f (w.1,w.2.1)} at hj
    simpa only [not_lt] using hj
  refine ⟨h hj',?_,?_⟩
  · intro x y z hxy hyz
    filter_upwards [hxy,hyz] with i h k
    exact h.trans k
  intro x y
  exact Ultrafilter.eventually_or.mp (.of_forall fun _ => le_total _ _)

theorem below (h : Decides L u a) (ht : Tests L) (t : I → ℝ) (hf : DefMap L univ f) :
    Decided L u (fun i x => f (a i,x) < t i) := by
  let R := fun x y => ∀ᶠ i in u, f (a i,x) ≤ f (a i,y)
  let C := {x | ∀ᶠ i in u, f (a i,x) < t i}
  have hc : Lower R C := by
    intro x y hxy hy
    filter_upwards [hxy,hy] with i h₁ h₂
    exact h₁.trans_lt h₂
  let p := DefMap.var (T := L) (X := (A × ℝ) × E)
  have hline : Tested L ℝ C :=
    line_trace ht u (fun i => (a i,t i)) (((p.fst.fst.pair p.snd).map hf).less p.fst.snd)
  exact cut_named ht (h.order hf) hc hline

theorem above (h : Decides L u a) (ht : Tests L) (t : I → ℝ) (hf : DefMap L univ f) :
    Decided L u (fun i x => t i < f (a i,x)) := by
  have hg : DefMap L univ (fun p => 0-f p) := (DefMap.const 0).sub hf
  simpa only [zero_sub,neg_lt_neg_iff] using h.below ht (fun i => -t i) hg

end Decides

end Speissegger.Limits
