import LeafSources

/-!
# Assigning every positive input cost to individual leaves

This uses the exhaustion and charging arguments of
`SharpPfaffian.Geometry.Tabulation` and `Charges`. The ambient
restriction is exhausted before intersecting with any leaf. Subtract
the missing frontier to recover the leaf exactly.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

open Triangular (cost_univ padded padding le_padded margin tableFormat tableExponent
  inputFormat inputExponent BasePieces closure_cost)
variable {A L : Assignment} {m F D : ℕ} {W : Set (RealSpace m)} {E v r : ℕ → ℕ}

theorem System.closed_on (P : System W) (j : ℕ) :
    W ∩ P.locus j = closure (W ∩ P.locus j) \ (closure W \ W) := by
  ext x
  constructor
  · exact fun hx => ⟨subset_closure hx,fun h => h.2 hx.1⟩
  rintro ⟨hx,hn⟩
  have hw : x ∈ W := Classical.byContradiction (fun h => hn ⟨closure_mono inter_subset_left hx,h⟩)
  exact ⟨hw,P.relative_closed j ⟨hx,hw⟩⟩

def zeroSystem (W : Set (RealSpace m)) := (System.free m).restrict (subset_univ W)

theorem zero_locus (W : Set (RealSpace m)) : (zeroSystem W).locus m = univ := by
  exact System.free_locus m

theorem zero_kernels (hm : m+m ≤ F) : Kernels A (zeroSystem W) F D :=
  fun _ => ⟨univ,cost_univ hm,fun _ _ _ => iff_of_true (mem_univ _) rfl⟩

theorem closed_base (hm : m+m ≤ F) (hc : IsClosed W) (hw : Cost A m W F D) :
    RelativeBlocks A m univ W F D := by
  have h := RelativeBlocks.block (zeroSystem W) hm hc hw (zero_kernels hm)
  rwa [zero_locus,inter_univ] at h

theorem model_table (src : SourceEstimate (RelativeBlocks A) E) (P : System W)
    (hw : IsLocallyClosed W) (hc : baseCost A P F D W) :
    table compress (sources (RelativeBlocks A)) m (W ∩ P.locus m)
      (tableFormat F) ((D+2)^tableExponent E F) := by
  obtain ⟨hm,hr,hW⟩ := hc
  obtain ⟨v⟩ := margin (by omega) hW hw
  let G := padded id F
  let d := 5*D+36*m+40
  let K (i : ℕ) : Compact m := ⟨(v.compact i : Set (RealSpace m)) ∩ P.locus m,
    P.compact _ (v.compact i).isCompact (v.compact_subset i)⟩
  have hG : F+4*m+4+1 ≤ G := by dsimp [G,padded]; omega
  have hd : d+2 ≤ (D+2)^G := by
    have h := padding id F D
    change 64*((D+2)^id F+D+F+1) ≤ (D+2)^G at h
    unfold d; omega
  have hs (i : ℕ) : sources (RelativeBlocks A) m (K i : Set (RealSpace m)) G (d+2*G+3) := by
    have hx := relative_source P (by omega : m+m ≤ F+4*m+4) (v.compact i).isCompact
      (v.compact_subset i) (v.compact_cost (by omega) i) (hr.mono (by omega) (by omega))
    exact sources_mono hx hG (by unfold d; omega)
  have hmono : Monotone K := fun i j h => inter_subset_inter_left _ (v.compact_mono h)
  have hcov : (⋃ i, (K i : Set (RealSpace m))) = W ∩ P.locus m := by
    change (⋃ i, (v.compact i : Set (RealSpace m)) ∩ P.locus m) = _
    rw [← iUnion_inter,v.union_compact]
  have hgraph : table compress (sources (RelativeBlocks A)) m (closure (W ∩ P.locus m))
      (G+G) (atomDegree E G d) := by
    rw [← recover]
    exact table_leaf (by omega) (src.compressed hmono hs hcov)
  have hcl : IsClosed (closure W \ W) := isOpen_compl_iff.mp hw.isOpen_coborder
  have hcost : Cost A m (closure W \ W) G d :=
    ((closure_cost (by omega) hW).inter hW.compl).enlarge (by omega) (by unfold d; omega)
  have hgap := src.closed_block (by omega) (by omega) (closed_base (by omega) hcl hcost) hcl
  rw [P.closed_on]
  refine table_mono (table_diff hgraph hgap) le_rfl ?_
  have hh := (atom_degree E G d).trans (Nat.pow_le_pow_left hd _)
  change 2*atomDegree E G d ≤ (D+2)^(G * atomExponent E G + 1)
  rw [pow_succ,pow_mul,mul_comm]
  exact Nat.mul_le_mul hh (by omega)

/-- Every degree-positive presentation of both inputs is retained. -/
def Leaves (A : Assignment) : Assignment := fun n L F D =>
  ∃ U d, IsLeaf U d L ∧ 0 < D ∧ Cost A n U F D ∧ Cost A (n+n) (incidence U d) F D

def Inputs (A L : Assignment) (v r : ℕ → ℕ) : Prop :=
  ∀ m X F D, L m X F D → m ≤ F ∧ 0 < D ∧
    ∃ (W : Set (RealSpace m)) (P : System W), IsLocallyClosed W ∧
      baseCost A P (v F) ((D+2)^r F) W ∧ W ∩ P.locus m = X

theorem inputs {H : ℕ → ℕ} (hs : Sharp L A H) : Inputs A (Leaves A) id (fun _ => 1) := by
  rintro n X F D ⟨U,d,h,hD,hU,hI⟩
  have hn := hs.arity _ _ _ _ hI
  obtain ⟨x,hx⟩ := h.connected.1
  obtain ⟨i,_⟩ := h.chart x hx
  -- Repetition gives the same locus and avoids padding the unused slots.
  let P : System U := ⟨fun _ => h.condition⟩
  have hk : Kernels A P F D := by
    intro j
    refine ⟨incidence U d,hI,fun y hy v => ?_⟩
    change join (y,v) ∈ incidence U d ↔ v ∈ (h.row y).ker
    simp only [incidence,mem_ofPred_eq,left_join,right_join,h.ker hy,hy,true_and]
  have he : U ∩ P.locus n = X := by
    ext y
    exact ⟨fun hy => hy.2 i i.isLt,fun hy => ⟨h.subset hy,fun _ _ => hy⟩⟩
  have hd : D ≤ (D+2)^1 := by simp
  exact ⟨by omega,hD,U,P,h.domain.isLocallyClosed,⟨hn,hk.mono le_rfl hd,hU.enlarge le_rfl hd⟩,he⟩

private theorem estimate (F D : ℕ) (E v r : ℕ → ℕ) :
    (D+2)^r F * ((D+2)^r F+2)^tableExponent E (padded v F) ≤ (D+2)^inputExponent E v r F := by
  have hp := padding r F D
  rw [inputExponent,pow_mul,pow_succ,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)

theorem Inputs.charges (src : SourceEstimate (RelativeBlocks A) E) (h : Inputs A L v r) :
    Extension.Charges L (RelativeBlocks A) (inputFormat v) (inputExponent E v r) := by
  refine ⟨fun n X F D hx => (h n X F D hx).1,fun n X F hx => ((h n X F 0 hx).2.1.false).elim,?_⟩
  intro n X F D hx _
  obtain ⟨_,_,W,P,hw,⟨hn,hk,hW⟩,rfl⟩ := h _ _ _ _ hx
  have ht : v F ≤ padded v F := by unfold padded; omega
  have hc : baseCost A P (padded v F) ((D+2)^r F) W := ⟨hn.trans ht,hk.mono ht le_rfl,hW.enlarge ht le_rfl⟩
  exact table_mono (model_table src P hw hc) le_rfl
    ((Nat.le_mul_of_pos_left _ (by positivity)).trans (estimate F D E v r))

theorem piece_charges (src : SourceEstimate (RelativeBlocks A) E) (h : BasePieces A v r)
    (ha : ∀ n X F D, Cost A n X F D → n ≤ F) (hz : Extension.TrivialAtZero (Cost A)) :
    Extension.Charges (Cost A) (RelativeBlocks A) (inputFormat v) (inputExponent E v r) := by
  classical
  refine ⟨ha,hz,?_⟩
  intro n X F D hx _
  obtain ⟨s,hs,he,hc⟩ := h _ _ _ _ hx
  have hn := ha n X F D hx
  have ht : v F ≤ padded v F := by unfold padded; omega
  have hn' : n+n ≤ padded v F := by unfold padded; omega
  have hh (Y) (hY : Y ∈ s) : table compress (sources (RelativeBlocks A)) n Y
      (inputFormat v F) (((D+2)^r F+2)^tableExponent E (padded v F)) := by
    have hK : baseCost A (zeroSystem Y) (padded v F) ((D+2)^r F) Y :=
      ⟨hn',zero_kernels hn',(hc Y hY).2.enlarge ht le_rfl⟩
    have he := model_table src (zeroSystem Y) (hc Y hY).1 hK
    rwa [zero_locus,inter_univ] at he
  have hd : Depends X s.toList := by
    intro x y hxy
    rw [he]
    simp only [mem_iUnion]
    exact exists_congr fun Y => exists_congr fun hY => hxy _ (Finset.mem_toList.mpr hY)
  have hF : n ≤ inputFormat v F := by
    change n ≤ padded id (padded v F) + padded id (padded v F)
    have := le_padded id (padded v F); omega
  refine table_mono (table_boolean s.toList hF hd (fun Y hY => hh Y (Finset.mem_toList.mp hY))) le_rfl ?_
  rw [Finset.length_toList]
  exact (Nat.mul_le_mul_right _ hs).trans (estimate F D E v r)

end SharpLN.Rolle
