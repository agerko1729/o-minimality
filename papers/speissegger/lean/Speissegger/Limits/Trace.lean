module

public import Speissegger.Limits.Test

@[expose] public section

/-!
# Definability of ultrafilter traces over the reals

The parameter sequence and ultrafilter are arbitrary.
In particular, no definable dependence on the index
is assumed. This is the real-base instance of the
Marker–Steinhorn definability property.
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

variable {I : Type} {u : Ultrafilter I} {a : I → A}

theorem Decides.paired (h : Decides L u a) (ht : Tests L) (t : I → ℝ) :
    Decides L u (fun i => (a i,t i)) := by
  intro E _ _ _ S hS
  let T := {w : (A × E) × ℝ | ((w.1.1,w.2),w.1.2) ∈ S}
  let p := DefMap.var (T := L) (X := (A × E) × ℝ)
  have hT : Definable L T := ((p.fst.fst.pair p.snd).pair p.fst.snd).test hS
  obtain ⟨D⟩ := graphs ht (boundary_definable hT) (boundary_finite ht hT)
  let g := fun w j => D.f j w
  let q := fun j w => pick (g w) j
  have hq (j) : DefMap L univ (q j) := pick_definable D.named j
  have htest (j) : Decided L u (fun i x => ((a i,x),q j (a i,x)) ∈ T) :=
    h ((DefMap.var.pair (hq j)).test hT)
  have hcomp (j) : Decided L u (fun i x => Same (g (a i,x)) (t i) (q j (a i,x))) := by
    apply Decided.all
    intro k
    have h₁ : Decided L u (fun i x => q j (a i,x) < D.f k (a i,x)) := h ((hq j).less (D.named k))
    have h₂ : Decided L u (fun i x => D.f k (a i,x) < q j (a i,x)) := h ((D.named k).less (hq j))
    exact ((h.above ht t (D.named k)).equivalence h₁).both ((h.below ht t (D.named k)).equivalence h₂)
  have he : trace u (fun i => (a i,t i)) S =
      {x | ∀ᶠ i in u, ∃ j, ((a i,x),q j (a i,x)) ∈ T ∧ Same (g (a i,x)) (t i) (q j (a i,x))} := by
    ext x
    apply eventually_congr
    refine .of_forall fun i => ?_
    exact test_iff (C := sliceAt T (a i,x)) (f := g (a i,x)) (D.covers _) (t i)
  rw [he]
  exact Decided.some (fun j => (htest j).both (hcomp j))

theorem decides_coords (ht : Tests L) (u : Ultrafilter I) {n : ℕ} (a : I → Coord n) :
    Decides L u a := by
  induction n with
  | zero =>
    intro E _ _ _ S hs
    have h (i) : a i = 0 := Subsingleton.elim _ _
    have he : trace u a S = sliceAt S 0 := by
      ext x
      simp only [trace,mem_ofPred_eq,h,eventually_const,sliceAt]
    rw [he]
    exact COne.slice_definable hs _
  | succ n ih =>
    let e := append n
    let f := fun i => (e.symm (a i)).1
    let g := fun i => (e.symm (a i)).2
    have he : (e ∘ (fun i => (f i,g i))) = a := funext fun i => e.apply_symm_apply _
    rw [← he]
    intro E _ _ _ S hs
    exact Decides.map (Decides.paired (ih f) ht g) (linear_map e) hs

theorem definable_trace (ht : Tests L) (u : Ultrafilter I) (a : I → A)
    {S : Set (A × E)} (hs : Definable L S) : Definable L (trace u a S) := by
  let e := (Module.finBasis ℝ A).equivFun.toContinuousLinearEquiv
  have he : (e.symm ∘ e ∘ a) = a := funext fun _ => e.symm_apply_apply _
  rw [← he]
  exact Decides.map (decides_coords ht u (e ∘ a)) (linear_map e.symm) hs

end Speissegger.Limits
