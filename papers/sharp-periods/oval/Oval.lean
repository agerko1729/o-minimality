import Std

/-!
Arithmetic in the Legendre oval estimate (Theorem 2.4 of the period paper).
There are no polynomials or curves in this file. Integers denote degree
bounds or counts. The inputs for a factor are the inequalities obtained
in the paper by Bézout, cutting branches and applying Rolle's theorem.
-/

namespace LegendreOval

-- Add degree bounds at products, take maxima at sums, and subtract the
-- order at derivatives. A negative degree bound signifies a zero term.
def H (d : Int) := d + d + (d - 1)
def J (d : Int) := max (d + 2*(d - 1)) (2*d + (d - 2))
def A (d : Int) := 2*d + H d
def B (d : Int) := max (2*d + J d) (d + (d - 1) + H d)
def C (d : Int) := max (max (2*(d - 1)) (d + (d - 2)) + H d)
                        (max (d + (d - 1) + J d) (2*d + 3*(d - 1)))

-- Terms from y'', y' and y after clearing Q_y^3.
def residual (d m : Int) :=
  max (A d + (m - 2) + 2*(m - 1)) (max (B d + 3*(m - 1)) (C d + 1 + 3*(m - 1)))

def DegreeBounds : Prop := ∀ d m : Int,
  A d = 5*d - 1 ∧ B d = 5*d - 2 ∧ C d = 5*d - 3 ∧ residual d m = 5*d + 3*m - 5

theorem degrees : DegreeBounds := by
  intro d m
  unfold residual A B C H J
  omega

structure Piece where
  components : Int
  zeros : Int

def Piece.valid (p : Piece) : Prop :=
  (p.zeros = 0 ∧ p.components ≤ 1) ∨ (0 ≤ p.zeros ∧ p.components ≤ 2 + p.zeros)

def total {α : Type} (weight : α → Int) : List α → Int
  | [] => 0
  | h :: t => weight h + total weight t

-- k retained pieces from one graph require at least max(0,k-1) cuts.
-- Count these incidences once by graphs and then by vertical lines.
def extra (k : Int) := max 0 (k-1)

private theorem by_graph (ks : List Int) :
    total id ks ≤ Int.ofNat ks.length + total extra ks := by
  induction ks with
  | nil => simp [total]
  | cons k xs ih =>
    simp only [total, List.length_cons, id, extra]
    rw [show Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 by rfl]
    omega

private theorem by_line (m : Int) (hits : List Int) (hm : ∀ a ∈ hits, a ≤ m) :
    total id hits ≤ m * Int.ofNat hits.length := by
  induction hits with
  | nil => simp [total]
  | cons a xs ih =>
    have ha := hm a (by simp)
    have hx := ih (fun b hb => hm b (List.mem_cons_of_mem a hb))
    simp only [total, List.length_cons, id]
    rw [show Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 by rfl]
    grind

def CutBound : Prop := ∀ (d m : Int) (ks hits : List Int),
  1 ≤ m → 2 * Int.ofNat ks.length ≤ 2*m*(m-1) + 2*m →
  Int.ofNat hits.length ≤ 2*d-1 → (∀ a ∈ hits, a ≤ m) →
  total extra ks ≤ total id hits →
  Int.ofNat ks.length ≤ m*m ∧ total id ks ≤ m*m + m*(2*d-1)

theorem cuts : CutBound := by
  intro d m ks hits hm hg hl ha he
  have hk := by_graph ks
  have hc := by_line m hits ha
  have hdiff := Int.mul_nonneg (show 0 ≤ m by omega)
                               (show 0 ≤ 2*d-1 - Int.ofNat hits.length by omega)
  grind

theorem pieces (ps : List Piece) (hp : ∀ p ∈ ps, Piece.valid p) :
    total Piece.components ps ≤ 2 * Int.ofNat ps.length + total Piece.zeros ps := by
  induction ps with
  | nil => simp [total]
  | cons p xs ih =>
    have h := hp p (by simp)
    have hx := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
    unfold Piece.valid at h
    simp only [total, List.length_cons]
    rw [show Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 by rfl]
    omega

structure Factor where
  degree : Int
  components : Int

-- Vertical factors cost at most m. For a nonvertical factor, ks gives
-- retained piece counts for the marked graphs. The list hits counts incidences
-- by line. The singular points satisfy Q = Q_y = 0.
-- For a residual vanishing identically, charge zero and at most one
-- component per piece.
def Factor.valid (d : Int) (f : Factor) : Prop :=
  let m := f.degree
  1 ≤ m ∧ (f.components ≤ m ∨
    ∃ (singular : Int) (ks hits : List Int) (ps : List Piece),
      singular ≤ m*(m-1) ∧
      2 * Int.ofNat ks.length ≤ 2*m*(m-1) + 2*m ∧
      Int.ofNat hits.length ≤ 2*d-1 ∧ (∀ a ∈ hits, a ≤ m) ∧
      total extra ks ≤ total id hits ∧ Int.ofNat ps.length = total id ks ∧
      (∀ p ∈ ps, Piece.valid p) ∧
      (total Piece.zeros ps = 0 ∨ total Piece.zeros ps ≤ m * residual d m) ∧
      f.components ≤ singular + total Piece.components ps)

def cost (d m : Int) := 6*m*m + (9*d-8)*m

theorem per_factor (d : Int) (f : Factor) (hd : 1 ≤ d) (hf : f.valid d) :
    f.components ≤ cost d f.degree := by
  obtain ⟨hm, hv | ⟨s, ks, hits, ps, hs, hg, hl, ha, he, hsizes, hp, hz, hn⟩⟩ := hf
  · have h := Int.mul_nonneg (show 0 ≤ 6*f.degree + 9*d - 9 by omega)
                             (show 0 ≤ f.degree by omega)
    unfold cost
    grind
  · have hc := (cuts d f.degree ks hits hm hg hl ha he).2
    have h := pieces ps hp
    rw [(degrees d f.degree).2.2.2] at hz
    have hpos := Int.mul_nonneg (show 0 ≤ f.degree by omega)
                                (show 0 ≤ 5*d + 3*f.degree - 5 by omega)
    unfold cost
    grind

theorem factors (d : Int) (fs : List Factor) (hd : 1 ≤ d)
    (hf : ∀ f ∈ fs, f.valid d) :
    0 ≤ total Factor.degree fs ∧ total Factor.components fs ≤ cost d (total Factor.degree fs) := by
  induction fs with
  | nil => simp [total, cost]
  | cons f xs ih =>
    have h := hf f (by simp)
    obtain ⟨hn, hx⟩ := ih (fun g hg => hf g (List.mem_cons_of_mem f hg))
    have hy := per_factor d f hd h
    have hm : 1 ≤ f.degree := h.1
    have hpos := Int.mul_nonneg (show 0 ≤ f.degree by omega) hn
    simp only [total]
    unfold cost at *
    grind

def bound (d r : Int) := cost d r + 2*d - 1

-- Add the exceptional set once, after taking the union over all factors.
def Inputs (d r n : Int) : Prop :=
  n ≤ d ∨ n ≤ d*r ∨
  ∃ (fs : List Factor) (exceptional : Int),
    (∀ f ∈ fs, f.valid d) ∧ total Factor.degree fs ≤ r ∧
    exceptional ≤ 2*d - 1 ∧ n ≤ exceptional + total Factor.components fs

def UpperBound : Prop := ∀ d r n : Int, 1 ≤ d → 1 ≤ r → Inputs d r n → n ≤ bound d r

theorem upper : UpperBound := by
  intro d r n hd hr h
  have hpos := Int.mul_nonneg (show 0 ≤ 6*r + 8*d - 8 by omega) (show 0 ≤ r by omega)
  have hdpos := Int.mul_nonneg (show 0 ≤ d by omega) (show 0 ≤ r-1 by omega)
  unfold bound cost
  rcases h with h | h | ⟨fs, e, hv, hm, he, hc⟩
  · grind
  · grind
  · obtain ⟨hn, hf⟩ := factors d fs hd hv
    have hdiff := Int.mul_nonneg (show 0 ≤ r - total Factor.degree fs by omega)
      (show 0 ≤ 6*(r + total Factor.degree fs) + 9*d - 8 by omega)
    unfold cost at hf
    grind

-- Numerical substitution only for the separate Pfaffian comparison.
def pfaffian (d r : Int) := 2*d + 1 + 8*d*(d+1)*r*(2*d+r+5)^3

def Example107 : Prop :=
  bound 5 2 = 107 ∧ pfaffian 5 2 = 2358251 ∧ ∀ n : Int, Inputs 5 2 n → n ≤ 107

theorem example107 : Example107 :=
  ⟨rfl, by decide, fun n h => upper 5 2 n (by decide) (by decide) h⟩

end LegendreOval
