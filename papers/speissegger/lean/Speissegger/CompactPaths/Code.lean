module

public import Speissegger.CompactPaths.Join
public import Speissegger.CompactPaths.Tree
public import Speissegger.CompactPaths.Profile

/-! # Graphs of parametrized paths assembled in a fixed finite tree -/

@[expose] public section
noncomputable section
open Set Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.CompactPaths.Profiles
open Question

set_option autoImplicit false

def Describes (Q : Profiles) (K : ℝ) (γ : Path) (a b : ℝ) :=
  ∃ g, Frechet.Change g 0 1 a b ∧ Q.Has (γ ∘ g) ∧ Pace (γ ∘ g) K

def doubleGraph (Q : Profiles) : Set ((Q.Par × Q.Par) × ℝ × Space) :=
  {w | if w.2.1 ≤ half then (w.1.1,2*w.2.1,w.2.2) ∈ Q.graph
    else (w.1.2,2*w.2.1-1,w.2.2) ∈ Q.graph}

theorem defined_double (Q : Profiles) : Definable sourceAtoms Q.doubleGraph := by
  let w := DefMap.var (T := sourceAtoms) (X := (Q.Par × Q.Par) × ℝ × Space)
  let g := (DefMap.const (2:ℝ)).smul w.snd.fst
  have h := Frechet.def_le w.snd.fst (DefMap.const half)
  have hl := (w.fst.fst.pair (g.pair w.snd.snd)).test Q.defined
  have hr := (w.fst.snd.pair ((g.sub (DefMap.const 1)).pair w.snd.snd)).test Q.defined
  have he : Q.doubleGraph = {w | w.2.1 ≤ half ∧ (w.1.1,2*w.2.1,w.2.2) ∈ Q.graph} ∪
      {w | ¬ w.2.1 ≤ half ∧ (w.1.2,2*w.2.1-1,w.2.2) ∈ Q.graph} := by
    ext s
    simp only [doubleGraph,mem_ofPred_eq,mem_union]
    split <;> tauto
  rw [he]
  exact (h.inter hl).union (h.compl.inter hr)

def double (Q : Profiles) : Profiles := ⟨Q.Par × Q.Par,Q.doubleGraph,Q.defined_double⟩

variable {Q : Profiles} {γ p q : Path} {K a b c : ℝ}

theorem Has.splice (hp : Q.Has p) (hq : Q.Has q) : Q.double.Has (splice p q) := by
  obtain ⟨u,hu⟩ := hp
  obtain ⟨v,hv⟩ := hq
  refine ⟨(u,v),fun t ht z => ?_⟩
  change (if t ≤ half then (u,2*t,z) ∈ Q.graph else (v,2*t-1,z) ∈ Q.graph) ↔
    (if t ≤ half then p (2*t) else q (2*t-1)) = z
  by_cases hs : t ≤ half
  · rw [ite_eq_left hs,ite_eq_left hs]
    exact hu _ (first.maps ⟨ht.1,hs⟩) z
  rw [ite_eq_right hs,ite_eq_right hs]
  exact hv _ (second.maps ⟨le_of_not_ge hs,ht.2⟩) z

theorem Describes.join (h : Q.Describes K γ a b) (k : Q.Describes K γ b c) :
    Q.double.Describes (2*K) γ a c := by
  obtain ⟨f,hf,hu,hu'⟩ := h
  obtain ⟨g,hg,hv,hv'⟩ := k
  refine ⟨splice f g,joins hf hg,?_⟩
  rw [comp_splice]
  exact ⟨hu.splice hv,hu'.splice hv' (congrArg γ (hf.stop.trans hg.start.symm))⟩

def iterate (Q : Profiles) : ℕ → Profiles
  | 0 => Q
  | n+1 => (Q.iterate n).double

theorem realize {P : ℝ → ℝ → Prop} {n : ℕ}
    (h : Tree P n a b) (hab : a < b)
    (hQ : ∀ u v, a ≤ u → u < v → v ≤ b → P u v → Q.Describes K γ u v) :
    (Q.iterate n).Describes (2^n*K) γ a b := by
  induction n generalizing a b with
  | zero => simpa only [pow_zero,one_mul,iterate] using hQ a b le_rfl hab le_rfl h
  | succ n ih =>
    obtain ⟨r,hr,hl,hk⟩ := h
    have h₁ := ih hl hr.1 (fun u v hu huv hv => hQ u v hu huv (hv.trans hr.2.le))
    have h₂ := ih hk hr.2 (fun u v hu huv hv => hQ u v (hr.1.le.trans hu) huv hv)
    rw [iterate,pow_succ',mul_assoc]
    exact h₁.join h₂

end Speissegger.CompactPaths.Profiles
