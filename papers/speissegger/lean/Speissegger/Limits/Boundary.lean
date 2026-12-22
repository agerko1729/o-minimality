module

public import Speissegger.Limits.Profile
public import Speissegger.Limits.Cover

@[expose] public section

/-!
# Reconstructing sets from unary boundaries

A uniformly definable finite list containing each true
boundary suffices. Values at the sample points require
only tests over the base parameter space.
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

theorem named_iff {p q : A → Prop} (h : Definable L {x | p x}) (k : Definable L {x | q x}) :
    Definable L {x | p x ↔ q x} := by
  simp only [iff_iff_implies_and_implies]
  exact (h.imp k).inter (k.imp h)

theorem named_all {ι : Type} [Finite ι] {p : ι → A → Prop} (h : ∀ i, Definable L {x | p i x}) :
    Definable L {x | ∀ i, p i x} := by
  rw [ofPred_forall]
  exact Definable.finite_iInter h

theorem named_some {ι : Type} [Finite ι] {p : ι → A → Prop} (h : ∀ i, Definable L {x | p i x}) :
    Definable L {x | ∃ i, p i x} := by
  rw [ofPred_exists]
  exact Definable.finite_iUnion h

def boundary (S : Set (A × ℝ)) := {w : A × ℝ | w.2 ∈ frontier (sliceAt S w.1)}

theorem boundary_definable {S : Set (A × ℝ)} (hs : Definable L S) : Definable L (boundary S) :=
  hs.slice_closure.inter (COne.interior_definable hs).compl

theorem boundary_finite (ht : Tests L) {S : Set (A × ℝ)} (hs : Definable L S) (a : A) :
    (frontier (sliceAt S a)).Finite := by
  apply ((COne.finite_rim ht hs a).union (COne.finite_rim ht hs.compl a)).subset
  intro x hx
  by_cases hm : x ∈ sliceAt S a
  · exact .inl ⟨hm,hx.2⟩
  have hf : x ∈ frontier (sliceAt S a)ᶜ := by rwa [frontier_compl]
  exact .inr ⟨hm,hf.2⟩

theorem countable_finite (ht : Tests L) {S : Set (A × E)} (hs : Definable L S)
    (a : A) (hc : (sliceAt S a).Countable) : (sliceAt S a).Finite := by
  obtain ⟨D⟩ := pieces ht hs
  let _ := D.finite
  have hf (j : D.Index) : (sliceAt (D.piece j) a).Finite :=
    (hc.isTotallyDisconnected _ (fun _ hy => (D.cover _).mpr ⟨j,hy⟩) (D.conn j a)).finite
  apply (Set.finite_iUnion hf).subset
  intro x hx
  exact mem_iUnion.mpr ((D.cover _).mp hx)

theorem named_same {ι : Type} [Finite ι] {f : ι → A → ℝ} {g h : A → ℝ}
    (hf : ∀ i, DefMap L univ (f i)) (hg : DefMap L univ g) (hh : DefMap L univ h) :
    Definable L {x | Same (fun i => f i x) (g x) (h x)} :=
  named_all (fun i => (named_iff (hg.less (hf i)) (hh.less (hf i))).inter
    (named_iff ((hf i).less hg) ((hf i).less hh)))

theorem named_of_boundary {C : Set E} {S : Set (A × ℝ)} {f : A × ℝ → E}
    (ht : Tests L) (hc : Tested L A C) (hf : DefMap L univ f)
    (hs : Definable L S) (hfin : ∀ a, (sliceAt S a).Finite)
    (hsub : ∀ a, frontier (sliceAt (f ⁻¹' C) a) ⊆ sliceAt S a) :
    Definable L (f ⁻¹' C) := by
  obtain ⟨D⟩ := graphs ht hs hfin
  let g := fun a i => D.f i a
  let q := fun j a => pick (g a) j
  have hq (j) : DefMap L univ (q j) := pick_definable D.named j
  have htest (j) : Definable L {a | f (a,q j a) ∈ C} :=
    hc _ ((DefMap.var.pair (hq j)).map hf)
  have he : f ⁻¹' C = {z | ∃ j, f (z.1,q j z.1) ∈ C ∧ Same (g z.1) z.2 (q j z.1)} := by
    ext ⟨a,t⟩
    exact test_iff (C := sliceAt (f ⁻¹' C) a) (f := g a)
      (fun x hx => D.covers a x (hsub a hx)) t
  rw [he]
  let p := DefMap.var (T := L) (X := A × ℝ)
  exact named_some (fun j => (p.fst.test (htest j)).inter
    (named_same (fun i => p.fst.map (D.named i)) p.snd (p.fst.map (hq j))))

end Speissegger.Limits
