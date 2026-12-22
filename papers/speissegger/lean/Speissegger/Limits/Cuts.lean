module

public import Speissegger.Limits.Orders

@[expose] public section

/-!
# Definability of cuts tested on curves

Induct on the ambient arity. If a cut remains undecided,
every interval spanning it passes the iterated interior
test. Along each vertical line, an entire such interval
then yields the cut. Thus every boundary point on that
line is witnessed by a large set of thresholds. This
condition is definable, and only countably many points
can satisfy it by considering thresholds on the fixed
grid. Hence finitely many do. Sampling on either side
of these points reduces the problem to lower arity.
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

variable {n : ℕ} {R : Coord (n+1) → Coord (n+1) → Prop}

def threshold (R : Coord (n+1) → Coord (n+1) → Prop) : Set ((Coord n × Coord (n+1)) × ℝ) :=
  {w | R (append n (w.1.1,w.2)) w.1.2}

theorem threshold_named (h : OrderTest L R) : Definable L (threshold R) := by
  let p := DefMap.var (T := L) (X := (Coord n × Coord (n+1)) × ℝ)
  exact h.test ((p.fst.fst.pair p.snd).map (linear_map (append n))) p.fst.snd

def jumps (R : Coord (n+1) → Coord (n+1) → Prop) : Set (Coord n × ℝ) :=
  {w | large (n+1) {z | w.2 ∈ frontier (sliceAt (threshold R) (w.1,z))}}

theorem jumps_named (h : OrderTest L R) : Definable L (jumps R) := by
  let p := DefMap.var (T := L) (X := (Coord n × ℝ) × Coord (n+1))
  have hj := ((p.fst.fst.pair p.snd).pair p.fst.snd).test (boundary_definable (threshold_named h))
  exact large_definable hj

theorem jumps_finite (ht : Tests L) (h : OrderTest L R) (a : Coord n) :
    (sliceAt (jumps R) a).Finite := by
  apply countable_finite ht (jumps_named h)
  have hf (z) : (frontier (sliceAt (threshold R) (a,z))).Finite :=
    boundary_finite ht (threshold_named h) _
  have hk : (⋃ z ∈ grid (n+1), frontier (sliceAt (threshold R) (a,z))).Countable :=
    (grid_countable _).biUnion (fun z _ => (hf z).countable)
  apply hk.mono
  intro t h
  obtain ⟨z,hz,ht⟩ := large_meets h
  exact mem_iUnion_of_mem z (mem_iUnion_of_mem hz ht)

theorem cut_step (ht : Tests L) (h : OrderTest L R) {C : Set (Coord (n+1))}
    (hc : Lower R C) (hline : Tested L ℝ C) (hbase : Tested L (Coord n) C) :
    Definable L C := by
  by_contra hd
  have span (l u : Coord (n+1)) (hl : l ∈ C) (hu : u ∉ C) : large (n+1) (gap R l u) := by
    by_contra hsmall
    obtain ⟨D⟩ := small_charts ht (h.gap_named l u) hsmall
    exact hd (h.gap_resolves hc hl hu (D.restrict (h.gap_named l u) hbase))
  apply hd
  apply named_of_equiv (append n)
  apply named_of_boundary ht hbase (linear_map (append n)) (jumps_named h) (jumps_finite ht h)
  intro a
  let f := fun t : ℝ => append n (a,t)
  have hf : DefMap L univ f := ((DefMap.const a).pair DefMap.var).map (linear_map (append n))
  obtain ⟨l,hl,u,hu,hgap⟩ := h.locate hc hd hf (hline _ hf)
  intro t hfr
  change large (n+1) {z | t ∈ frontier (sliceAt (threshold R) (a,z))}
  refine large_mono ?_ (span l u hl hu)
  intro z hz
  change t ∈ frontier {x | R (f x) z}
  rw [hgap z hz]
  exact hfr

theorem zero_named (C : Set (Coord 0)) : Definable L C := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact .empty
  have he : C = univ := Set.eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
  rw [he]
  exact .full

theorem cut_coords (ht : Tests L) {n : ℕ} {Q : Coord n → Coord n → Prop}
    (h : OrderTest L Q) {C : Set (Coord n)} (hc : Lower Q C) (hline : Tested L ℝ C) :
    Definable L C := by
  induction n with
  | zero => exact zero_named C
  | succ n ih =>
    apply cut_step ht h hc hline
    intro f hf
    exact ih (h.pull hf) (fun h h' => hc h h') (hline.pull hf)

theorem cut_named (ht : Tests L) {R : E → E → Prop} (h : OrderTest L R)
    {C : Set E} (hc : Lower R C) (hline : Tested L ℝ C) : Definable L C := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.symm
  have hf := linear_map (L := L) e
  exact named_of_equiv e (cut_coords ht (h.pull hf) (fun h h' => hc h h') (hline.pull hf))

end Speissegger.Limits
