import LeafProduct
import SharpPfaffian.Smooth.Geometry

/-!
# Smooth strata for base predicates and unoriented kernels

This is the rank partition of `SharpPfaffian.Smooth.Motion`, `Descent`
and `Geometry` applied to local constraints. Its formula tests are
exactly the existing ones. In particular they read only the charged
membership relations, without any test for membership in a leaf.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

open Extension.Smooth
open Triangular (padded cost_univ cost_project)

variable {m n : ℕ} {W : Set (RealSpace m)}

/-- Cost of a predicate for the kernel of each pointwise normal. -/
def Kernels (A : Assignment) (P : System W) (F D : ℕ) : Prop :=
  ∀ i : Fin m, ∃ X, Cost A (m+m) X F D ∧
    ∀ x ∈ W, ∀ v, join (x,v) ∈ X ↔ P.row i x v = 0

/-- Effective smooth partition of compact base predicates,
with coordinate mobility labels on all prefix kernels. -/
def BaseGeometry (A : Assignment) (u q : ℕ → ℕ) : Prop :=
  ∀ m F D (W : Set (RealSpace m)) (P : System W) (K : Compact m),
    m+m ≤ F → (K : Set (RealSpace m)) ⊆ W → Cost A m (K : Set (RealSpace m)) F D →
    Kernels A P F D →
      ∃ s : Finset (Stratum P), s.card ≤ (D+2)^q F ∧
        (K : Set (RealSpace m)) = (⋃ T ∈ s, T.source) ∧
        ∀ T ∈ s, IsLocallyClosed T.source ∧ Cost A m T.source (u F) ((D+2)^q F)

/-- Intersect a closed base set with constraints defined over it.
An outer polynomial box supplies compact support. -/
inductive RelativeBlocks (A : Assignment) : Blocks where
  | block {m F D : ℕ} {K : Set (RealSpace m)} (P : System K) :
      m+m ≤ F → IsClosed K → Cost A m K F D → Kernels A P F D →
      RelativeBlocks A m univ (K ∩ P.locus m) F D

variable {A : Assignment} {F G D d : ℕ} {P : System W}

theorem Kernels.mono (h : Kernels A P F D) (hf : F ≤ G) (hd : D ≤ d) : Kernels A P G d := by
  intro i
  obtain ⟨X,hX,he⟩ := h i
  exact ⟨X,hX.enlarge hf hd,he⟩

section
open Contact
variable {k : ℕ} {S : Set (RealSpace m)} {e : Fin k ↪ Fin m} {x : RealSpace m}
variable {L : Assignment} {H : ℕ → ℕ}

def givesRows (K : Rows m) (P : System W) :=
  ∀ i x, x ∈ W → ∀ v, join (x,v) ∈ K i ↔ P.row i x v = 0

theorem motion_iff {T : Set (RealSpace m)} (hx : x ∈ piece S e T) (hs : S ⊆ W)
    {K : Rows m} (hk : givesRows K P) (b : Flag m) :
    motion S e K b x ↔ CoordinateRanks.label
      (P.plane (fun y => (tangent S e y).range) b.1 x) b.2 := by
  change _ ↔ ∃ v, (v ∈ P.plane _ b.1 x ∧ (∀ i ∈ b.2.1, v i = 0)) ∧ v b.2.2 ≠ 0
  simp only [motion, velocity_iff hx, hk _ x (hs hx.1), System.mem_plane, and_assoc]

def stratum (hs : S ⊆ W) {K : Rows m} (hk : givesRows K P) (e : Fin k ↪ Fin m)
    (a : Color m) : Stratum P where
  source := piece S e (colorSet S e K a)
  subset := fun _ hx => hs hx.1
  plane := fun y => (tangent S e y).range
  charts := fun _ hx => ⟨k, piece_sheet hx⟩
  labels := by
    intro j hj x hx y hy
    funext b
    let t : Flag m := (⟨j, Nat.lt_succ_of_le hj⟩, b)
    apply propext
    exact ((motion_iff hx hs hk t).symm.trans ((relative_mem hx).2 t)).trans
      (((relative_mem hy).2 t).symm.trans (motion_iff hy hs hk t))

def controlled (A : Assignment) (F D : ℕ) (T : Stratum P) : Prop :=
  IsLocallyClosed T.source ∧ Cost A m T.source F D

theorem controlled_mono {T : Stratum P} {F' D' : ℕ} (ht : controlled A F D T)
    (hf : F ≤ F') (hd : D ≤ D') : controlled A F' D' T :=
  ⟨ht.1, ht.2.enlarge hf hd⟩

/-- All coordinates and all mobility colors are included. There is
no need to name connected components of the regular loci. -/
theorem peel (h : Sharp L A H) (hk : k ≤ m) (hs : S ⊆ W) (hc : Cost A m S F D)
    (hn : m+m ≤ F) (hr : Kernels A P F D) (hl : Small S (k+1)) :
    ∃ s : Finset (Stratum P), ∃ X : Set (RealSpace m),
      s.card ≤ gain m ∧ X ⊆ S ∧ Small X k ∧ S = (⋃ T ∈ s, T.source) ∪ X ∧
      Cost A m X (F+gain m) (nextDegree m D) ∧
      ∀ T ∈ s, controlled A (F+gain m) (nextDegree m D) T := by
  classical
  choose K hK he using hr
  have hkernel : givesRows K P := he
  have hs' : Test A F D 2 (fun z => z ∈ S) := Test.atom hc (by omega) id
  have hk' (i) : Test A F D 2 (fun z => z ∈ K i) := Test.atom (hK i) hn id
  let Q (e : Fin k ↪ Fin m) := colorSet S e K
  have ht (e : Fin k ↪ Fin m) (b) : Test A F D (colorWeight m) (fun x => x ∈ Q e b) :=
    color_test e hs' hk' b
  have hl' : Small (residual S Q) k := dimension_drop h ⟨_, _, hc⟩ hl Q
    (fun e b => ⟨_, _, (ht e b).cost⟩) (fun e x _ => color_covers e K x)
  let I := (Fin k ↪ Fin m) × Color m
  let p (i : I) := stratum hs hkernel i.1 i.2
  let s := Finset.univ.image p
  have hcard : s.card ≤ choices m := Finset.card_image_le.trans (choices_bound hk)
  have hge := gain_ge m
  have hp (T : Stratum P) (hT : T ∈ s) : controlled A (F+gain m) ((D+1)*width m) T := by
    obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_image.mp hT
    have hh := (piece_test e hs' (ht e b)).cost
    exact ⟨piece_closed S e (Q e b), hh.enlarge (by unfold width at hge; omega)
      (Nat.mul_le_mul_left _ (by unfold width; omega))⟩
  let Y := ⋃ T ∈ s, T.source
  have hy : Y = ⋃ e, ⋃ b, piece S e (Q e b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨T, hT, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨⟨e, b⟩, _, rfl⟩ := Finset.mem_image.mp hT
      exact mem_iUnion₂.mpr ⟨e, b, hx⟩
    · intro hx
      obtain ⟨e, b, hx⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨p (e,b), Finset.mem_image_of_mem _ (Finset.mem_univ _), hx⟩
  have hsub : Y ⊆ S := by
    rw [hy]
    exact iUnion₂_subset fun _ _ _ hx => hx.1
  have hX : residual S Q = S \ Y := by rw [hy]; rfl
  have hd : (D+1)*width m ≤ nextDegree m D :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (choices m))).trans (Nat.le_add_left _ _)
  refine ⟨s, residual S Q, hcard.trans hge.1, sdiff_subset, hl', ?_, ?_,
    fun T hT => controlled_mono (hp T hT) le_rfl hd⟩
  · change S = Y ∪ residual S Q
    rw [hX]
    exact (union_sdiff_cancel hsub).symm
  · rw [hX]
    have hy' : Cost A m Y (F+gain m) (s.card*((D+1)*width m)) :=
      finite_union s Stratum.source (by omega) (fun T hT => (hp T hT).2)
    exact (hc.inter hy'.compl).enlarge (by omega)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hcard.trans (Nat.le_succ _))) D)

/-- Simultaneous linear degree and degree-independent cardinality bounds. -/
theorem partition (h : Sharp L A H) (hs : S ⊆ W) (hc : Cost A m S F D)
    (hn : m+m ≤ F) (hr : Kernels A P F D) (hk : k ≤ m+1) (hl : Small S k) :
    ∃ s : Finset (Stratum P), s.card ≤ k * gain m ∧ S = (⋃ T ∈ s, T.source) ∧
      ∀ T ∈ s, controlled A (F+k*gain m) ((D+1)*(gain m)^k) T := by
  classical
  induction k generalizing S F D with
  | zero =>
    refine ⟨∅, by simp, ?_, by simp⟩
    simp [small_zero hl]
  | succ k ih =>
    obtain ⟨s, X, hs', hx, hl', he, hd, hp⟩ := peel h (by omega) hs hc hn hr hl
    have hnext : D ≤ nextDegree m D := Nat.le_add_right _ _
    obtain ⟨t, ht, he', hq⟩ := ih (hx.trans hs) hd (by omega)
      (hr.mono (by omega) hnext) (by omega) hl'
    have hf : F+gain m+k*gain m = F+(k+1)*gain m := by rw [Nat.succ_mul]; omega
    have hd' : (nextDegree m D + 1) * gain m ^ k ≤ (D+1)*gain m^(k+1) := by
      calc
        _ ≤ (D+1)*gain m * gain m ^ k := Nat.mul_le_mul_right _ (degree_bound m D)
        _ = _ := by rw [pow_succ]; ring
    have he'' : nextDegree m D ≤ (D+1)*gain m^(k+1) := by
      apply le_trans _ hd'
      have hge := gain_ge m
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
    refine ⟨s ∪ t, ?_, ?_, ?_⟩
    · have hb := Finset.card_union_le s t
      rw [Nat.succ_mul]
      omega
    · rw [Finset.set_biUnion_union, ← he', ← he]
    · intro T hT
      rcases Finset.mem_union.mp hT with hi | hi
      · exact controlled_mono (hp T hi) (by omega) he''
      · exact controlled_mono (hq T hi) hf.le hd'

/-- No compactness assumption on the base test. -/
theorem stratify (h : Sharp L A H) (hs : S ⊆ W) (hc : Cost A m S F D)
    (hr : Kernels A P (2*F) D) :
    ∃ s : Finset (Stratum P), s.card ≤ (D+2)^partitionRate F ∧ S = (⋃ T ∈ s, T.source) ∧
      ∀ T ∈ s, controlled A (partitionRate F) ((D+2)^partitionRate F) T := by
  have hm := h.arity _ _ _ _ hc
  obtain ⟨s, hcnt, he, hp⟩ := partition h hs (hc.enlarge (show F ≤ 2*F by omega) le_rfl)
    (by omega) hr le_rfl (small_top S)
  have hh := Nat.mul_le_mul (Nat.add_le_add_right hm 1) (gain_mono hm)
  have hge := gain_ge F
  have hd := (Nat.pow_le_pow_left (gain_mono hm) (m+1)).trans
    (Nat.pow_le_pow_right (by omega : 0 < gain F) (Nat.add_le_add_right hm 1))
  have hfmt : 2*F+(m+1)*gain m ≤ partitionRate F := by unfold partitionRate; omega
  have hdeg : (D+1)*gain m^(m+1) ≤ (D+2)^partitionRate F := by
    refine (Nat.le_add_right _ 2).trans ((linear_power D (gain m^(m+1))).trans ?_)
    exact Nat.pow_le_pow_right (by omega) (by unfold partitionRate; omega)
  have hu := Arity.index_le_power (by omega : 2 ≤ D+2) (partitionRate F)
  exact ⟨s, by omega, he, fun T hT => controlled_mono (hp T hT) hfmt hdeg⟩

theorem baseGeometry (h : Sharp L A H) : BaseGeometry A partitionRate partitionRate := by
  intro m F D W P K _ hk hc hr
  exact stratify h hk hc (hr.mono (by omega) le_rfl)

end

end SharpLN.Rolle
