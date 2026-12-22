module

public import Speissegger.Limits.Basic

@[expose] public section

/-!
# An iterated interior test

For a set of positive arity, retain just the bases where
the last-coordinate fibre contains an interval. Repeat.
Passing the test is uniformly definable and guarantees
a point of a fixed countable set in the original set.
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

abbrev Coord (n : ℕ) := Fin n → ℝ

def append (n : ℕ) : (Coord n × ℝ) ≃L[ℝ] Coord (n+1) :=
  (LinearEquiv.ofFinrankEq (Coord n × ℝ) (Coord (n+1))
    (show Module.finrank ℝ (Coord n × ℝ) = Module.finrank ℝ (Coord (n+1)) by
      simp [Coord,Module.finrank_prod])).toContinuousLinearEquiv

variable {n : ℕ}

theorem linear_map (e : E ≃L[ℝ] F) : DefMap L univ e := DefMap.var.apply e.toContinuousLinearMap

def base (S : Set (Coord (n+1))) := {v | (interior (sliceAt (append n ⁻¹' S) v)).Nonempty}

def large : (n : ℕ) → Set (Coord n) → Prop
  | 0,S => S.Nonempty
  | n+1,S => large n (base S)

def grid : (n : ℕ) → Set (Coord n)
  | 0 => univ
  | n+1 => append n '' (grid n ×ˢ range (fun t : ℚ => (t:ℝ)))

theorem grid_countable (n : ℕ) : (grid n).Countable := by
  induction n with
  | zero => exact Set.toFinite _ |>.countable
  | succ n ih => exact (ih.prod (Set.countable_range (fun q : ℚ => (q:ℝ)))).image (append n)

theorem large_meets {S : Set (Coord n)} (h : large n S) : ∃ p ∈ grid n, p ∈ S := by
  induction n with
  | zero => obtain ⟨v,hv⟩ := h; exact ⟨v,mem_univ _,hv⟩
  | succ n ih =>
    obtain ⟨v,hv,x,hx⟩ := ih h
    obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (hab.1.trans hab.2)
    exact ⟨append n (v,(q:ℝ)),⟨(v,(q:ℝ)),⟨hv,q,rfl⟩,rfl⟩,hsub ⟨hq,hq'⟩⟩

theorem large_mono {S T : Set (Coord n)} (h : S ⊆ T) (hs : large n S) : large n T := by
  induction n with
  | zero => exact Set.Nonempty.mono h hs
  | succ n ih =>
    apply ih (S := base S) (T := base T) _ hs
    rintro x ⟨z,hz⟩
    have hsub : sliceAt (append n ⁻¹' S) x ⊆ sliceAt (append n ⁻¹' T) x := fun _ hy => h hy
    exact ⟨z,interior_mono hsub hz⟩

theorem base_definable {S : Set (Coord (n+1))} (hs : Definable L S) : Definable L (base S) :=
  (COne.interior_definable ((linear_map (append n)).test hs)).ex

theorem large_definable {S : Set (A × Coord n)} (h : Definable L S) :
    Definable L {a | large n (sliceAt S a)} := by
  induction n with
  | zero =>
    have h' : Definable L {w : A × Coord 0 | w ∈ S} := h
    exact h'.ex
  | succ n ih =>
    let p := DefMap.var (T := L) (X := (A × Coord n) × ℝ)
    have hd := (p.fst.fst.pair ((p.fst.snd.pair p.snd).map (linear_map (append n)))).test h
    have hb : Definable L {w : A × Coord n | w.2 ∈ base (sliceAt S w.1)} :=
      (COne.interior_definable hd).ex
    exact ih hb

end Speissegger.Limits
