module

public import PeriodSubcover.Block
public import PeriodLeray.Corners
public import PeriodLeray.Principal

@[expose] public section

/-! # Restricting a smooth presentation to a corner -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Refinement
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K : Type} [CommRing K] (A : Covering l K) (U W : Set (Index l))

structure Retraction where
  index : Index l → Index l
  mono : ∀ {i j}, Le i j → Le (index i) (index j)
  fixes : ∀ i ∈ U, i ∉ W → index i = i

namespace Retraction

variable {U W} (R : Retraction U W)

abbrev pull : Covering l K where
  ring i := A.ring (R.index i)
  ideal i := A.ideal (R.index i)
  restrict _ _ h := A.restrict _ _ (R.mono h)
  id _ := A.id _
  comp _ _ _ h k := A.comp _ _ _ (R.mono h) (R.mono k)
  along _ _ h := A.along _ _ (R.mono h)

instance [∀ i, Algebra.FiniteType K (A.ring i)] : ∀ i, Algebra.FiniteType K ((R.pull A).ring i) :=
  fun i => inferInstanceAs <| Algebra.FiniteType K (A.ring (R.index i))

instance [∀ i, Algebra.FormallySmooth K (A.ring i)] : ∀ i, Algebra.FormallySmooth K ((R.pull A).ring i) :=
  fun i => inferInstanceAs <| Algebra.FormallySmooth K (A.ring (R.index i))

instance [∀ i, Algebra ℂ (A.ring i)] : ∀ i, Algebra ℂ ((R.pull A).ring i) :=
  fun i => inferInstanceAs <| Algebra ℂ (A.ring (R.index i))

instance [Algebra ℂ K] [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)] :
    ∀ i, IsScalarTower ℂ K ((R.pull A).ring i) :=
  fun i => inferInstanceAs <| IsScalarTower ℂ K (A.ring (R.index i))

variable {A} {B : Covering l K} (p : Hom A B)

def map : Hom (R.pull A) (R.pull B) :=
  ⟨fun i => p.map (R.index i),fun _ _ h => p.comm _ _ (R.mono h),fun _ => p.along _⟩

theorem closed (h : p.Closed) : (R.map p).Closed := fun i => h (R.index i)

variable [Algebra ℂ K] (A : Covering l K) (i j : Index l) (n : ℕ)

theorem res_bij (he : j = i) : Bijective (res A n i j) := by
  subst j
  rw [res_self]
  exact Function.bijective_id

theorem next_comm (h : Le i j) (x : A.cochains.Space n i) :
    res A (n+1) i j (A.cochains.next n i x) = A.cochains.next n j (res A n i j x) := by
  unfold res
  rw [dite_eq_left h,dite_eq_left h]
  exact DeRham.commute _ (A.along i j h) x

theorem res_map (h : Le i j) : res (R.pull A) n i j = res A n (R.index i) (R.index j) := by
  unfold res
  rw [dite_eq_left h,dite_eq_left (R.mono h)]
  rfl

def block (hU : Upper U) (hW : Upper W) : Block A (R.pull A) U W where
  cell n i := res A n i (R.index i)
  bijective n i hi hw := res_bij A i _ n (R.fixes i hi hw)
  vertical n i hi hw x := next_comm A i _ n (by rw [R.fixes i hi hw]) x
  horizontal n i j hi hw he x := by
    have hi' : Le i (R.index i) := by rw [R.fixes i hi (mt (hW _ _ he) hw)]
    have hj : Le j (R.index j) := by rw [R.fixes j (hU _ _ he hi) hw]
    rw [R.res_map A i j n he]
    exact DFunLike.congr_fun ((res_comp A n i j _ he hj).trans (res_comp A n i _ _ hi' (R.mono he)).symm) x

end Retraction

variable (V : Finset (Vertex l)) (r : Index l)

def overSet := {i | setAt r ⊆ outside V i}
def excess := {i | ¬ outside V i ⊆ setAt r}

theorem over_upper : Upper (overSet V r) := fun _ _ h t => t.trans (outside_mono V h)
theorem excess_upper : Upper (excess V r) := fun _ _ h t e => t ((outside_mono V h).trans e)

theorem key_mono {i j : Index l} (h : Le i j) : key V i ⊆ key V j := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h (Finset.mem_filter.mp ha).2⟩

def retract : Retraction (overSet V r) (excess V r) where
  index i := node V r (key V i)
  mono h := node_mono V r (key_mono V h)
  fixes _ h e := reconstructed V (le_antisymm (not_not.mp e) h)

end SharpPeriods.Subcover


end

/-! # Principal local models on a single omitted intersection -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K)
    (V : Finset (Vertex l)) (r : Index l)

def Corner := Relative A (overSet V r) (excess V r)

theorem corner_iff : Corner A V r ↔ Corner ((retract V r).pull A) V r :=
  let h := over_upper V r
  let e := excess_upper V r
  ((retract V r).block A h e).equivalent h e

theorem splits_over : Splits V (overSet V r) := by
  intro j hj
  have he : Active (outside V j) := by
    obtain ⟨a,ha,hn⟩ := active r
    exact ⟨a,hj ha,hn⟩
  let i := index _ he
  have hi : setAt i = outside V j := setAt_index _ _
  refine ⟨i,?_,hi.symm⟩
  intro a ha
  exact Finset.mem_sdiff.mpr ⟨hi.symm ▸ hj ha,(Finset.mem_sdiff.mp (hj ha)).2⟩

variable {A V r} {R : Type} [CommRing R] [Algebra K R] (P : Coordinates A V r R)
    (h : Disjoint (setAt r) V)

def restricted : Coordinates (cap A (excess_upper V r)) V r R where
  I := P.I
  p := P.p
  cover := P.cover
  map := P.map
  comm := P.comm
  localize S := by
    have he : node V r S ∉ excess V r := not_not.mpr (outside_node h S).le
    rw [cap_out _ _ _ he]
    exact P.localize S

include P h in
theorem coordinates : Corner A V r := by
  let e := excess_upper V r
  let g := over_upper V r
  let B := cap A e
  have he : ExactCorners B V (overSet V r) := by
    intro j hj hd
    by_cases hz : j ∈ excess V r
    · intro n u _
      refine ⟨0,funext fun S => ?_⟩
      exact (cell_in e _ n A (e _ _ (below V j S) hz)).elim _ _
    have ht : outside V j = setAt j := Finset.sdiff_eq_self_of_disjoint hd
    have : j = r := setAt_injective (ht.symm.trans (le_antisymm (not_not.mp hz) hj))
    subst j
    exact (restricted P h).primitive h
  exact (relative_iff e).mpr ((he.rows (splits_over V r) g).acyclic g)

variable [∀ i, Algebra.FiniteType K (A.ring i)] (Q : Generators A)
    {B : Covering l K} [∀ i, Algebra.FiniteType K (B.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FormallySmooth K (B.ring i)]
    (q : Hom B ((retract V r).pull A)) (hq : q.Closed)

include hq in
theorem local_model : Corner Q.ambient V r ↔ Corner B V r := by
  let T := retract V r
  rw [corner_iff Q.ambient]
  exact relative_comparison (excess_upper V r) (over_upper V r)
    (T.map Q.π) (T.closed Q.π Q.closed) q hq

end SharpPeriods.Subcover


end

/-! # The filtration by omitted intersections -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.Subcover

variable {l k p : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K)
    (V : Finset (Vertex l)) (U : Set (Index l))

def layer (p : ℕ) := {j | j ∈ U ∧ p ≤ (outside V j).card}

theorem layer_zero : layer V U 0 = U := by ext;simp [layer]

theorem layer_ends : layer V U (Fintype.card (Vertex l)+1) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  exact fun j h => Nat.not_succ_le_self _ (h.2.trans (Finset.card_le_univ _))

def Corners := ∀ r ∈ U, Disjoint (setAt r) V → Corner A V r

variable {A V U} (s : Upper U) (r : Core V U p)

include s in
theorem layer_upper : Upper (layer V U p) := fun i j h hi =>
  ⟨s i j h hi.1,hi.2.trans (Finset.card_le_card (outside_mono _ h))⟩

theorem supp_mono {S : Set (Index l)} (h : S ⊆ U) : supported A S ≤ supported A U :=
  fun _ hu n i hi => hu n i (mt (h (a:=i)) hi)

include s in
theorem over_layer : overSet V r.val ⊆ layer V U p := by
  intro i hi
  exact ⟨s _ _ (hi.trans Finset.sdiff_subset) r.2.1,r.2.2.2 ▸ Finset.card_le_card hi⟩

theorem next_excess : layer V U (p+1) ⊆ excess V r.val := by
  intro i hi he
  have := (hi.2.trans (Finset.card_le_card he)).trans_eq r.2.2.2
  omega

theorem unique_layer {i : Index l} (he : i ∉ excess V r.val) (hi : i ∈ layer V U p) : outside V i = setAt r.val :=
  Finset.eq_of_subset_of_card_le (not_not.mp he) (r.2.2.2.symm ▸ hi.2)

theorem other_excess (a : Core V U p) (ha : a ≠ r) : overSet V a.val ⊆ excess V r.val := by
  intro i hi he
  apply ha
  exact Subtype.ext (setAt_injective (Finset.eq_of_subset_of_card_le (hi.trans he)
    (r.2.2.2.trans a.2.2.2.symm).le))

variable {x : A.cochains.Cochain} (hx : x ∈ supported A (layer V U p))

include hx in
theorem mask_layer : x-mask A (overSet V r.val) x ∈ supported A (excess V r.val) := by
  intro n i hi
  by_cases he : i ∈ layer V U p
  · exact mask_sub A (overSet V r.val) x n i (not_not.mpr (unique_layer r hi he).ge)
  simp only [Pi.sub_apply,mask,hx n i he,ite_self,sub_self]

include hx in
theorem solve (h : Corner A V r.val) (hg : x ∈ A.cochains.grade k)
    (hd : A.cochains.D x ∈ supported A (layer V U (p+1))) :
    ∃ y ∈ supported A (overSet V r.val), Before A k y ∧ x-A.cochains.D y ∈ supported A (excess V r.val) := by
  let z := mask A (overSet V r.val) x
  have hz := mask_layer r hx
  have he : A.cochains.D z ∈ supported A (excess V r.val) := by
    have hp := Submodule.sub_mem _ (supp_mono (next_excess r) hd) ((excess_upper V r.val).d hz)
    rwa [map_sub,sub_sub_cancel] at hp
  obtain ⟨y,hy,hb,hf⟩ := h k z (mask_supp A _ x) (mask_grade A _ k x hg) he
  exact ⟨y,hy,hb,by simpa only [z,sub_add_sub_cancel] using Submodule.add_mem _ hz hf⟩

end SharpPeriods.Subcover


end

/-! # Total acyclicity from the completed corners -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.Subcover

variable {l k p : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K)
    (V : Finset (Vertex l)) (U : Set (Index l))

variable {A V U} {W Z : Set (Index l)}

theorem Relative.trans (h : Relative A U W) (g : Relative A W Z) (h₁ : W ⊆ U) (h₂ : Z ⊆ W) : Relative A U Z := by
  intro k x hx hg hd
  obtain ⟨u,hu,he,hj⟩ := h k x hx hg (supp_mono h₂ hd)
  have hv : A.cochains.D (x-A.cochains.D u) ∈ supported A Z := by
    rwa [map_sub,A.cochains.squared A.cancel,sub_zero]
  obtain ⟨v,ht,hb,hz⟩ := g k _ hj (Submodule.sub_mem _ hg he.cycle.1) hv
  exact ⟨u+v,Submodule.add_mem _ hu (supp_mono h₁ ht),he.add hb,by rwa [map_add,sub_add_eq_sub_sub]⟩

theorem Relative.acyclic (h : Relative A U ∅) : Acyclic A U := by
  intro k x hx hg
  obtain ⟨y,hy,hb,hz⟩ := h k x hx hg.1 (by rw [hg.2];exact Submodule.zero_mem _)
  exact ⟨y,hy,hb.grade,hb.zero,funext fun n => funext fun i => (sub_eq_zero.mp (hz n i id)).symm⟩

namespace Corners

variable (h : Corners A V U) (s : Upper U) (g : Splits V U)

include h s g in
theorem layer_step (p : ℕ) : Relative A (layer V U p) (layer V U (p+1)) := by
  intro k x hx hg hd
  choose y hy hb hz using fun r : Core V U p => solve r hx (h r.val r.2.1 r.2.2.1) hg hd
  let u := ∑ r, y r
  have hv : u ∈ supported A (layer V U p) := Submodule.sum_mem _ (fun r _ => supp_mono (over_layer s r) (hy r))
  have he : Before A k u := by
    intro n i hi
    simp only [u,Finset.sum_apply,hb _ n i hi,Finset.sum_const_zero]
  refine ⟨u,hv,he,fun n i hi => ?_⟩
  by_cases hl : i ∈ layer V U p
  swap
  · exact (Submodule.sub_mem _ hx ((layer_upper s).d hv)) n i hl
  have ht : (outside V i).card = p := by
    have h₁ := hl.2
    have h₂ : ¬ p+1 ≤ (outside V i).card := fun hh => hi ⟨hl.1,hh⟩
    omega
  obtain ⟨j,hj,hw⟩ := g i hl.1
  let r : Core V U p := ⟨j,hj,hw ▸ outside_disjoint V i,hw ▸ ht⟩
  have hc : i ∉ excess V r.val := not_not.mpr hw.le
  change x n i-A.cochains.D u n i = 0
  simp only [u,map_sum,Finset.sum_apply]
  rw [Finset.sum_eq_single r]
  · exact hz r n i hc
  · intro a _ ha
    exact supp_mono (other_excess r a ha) ((over_upper _ _).d (hy a)) n i hc
  simp

include h s g in
theorem all_layers (p : ℕ) : Relative A U (layer V U p) := by
  induction p with
  | zero =>
    rw [layer_zero]
    exact fun _ x hx _ _ => ⟨0,Submodule.zero_mem _,fun _ _ _ => rfl,by rwa [map_zero,sub_zero]⟩
  | succ p ih =>
    exact ih.trans (h.layer_step s g p) (fun _ hi => hi.1) (fun _ hi => ⟨hi.1,(Nat.le_succ _).trans hi.2⟩)

include h s g in
theorem acyclic : Acyclic A U := by
  have he := h.all_layers s g (Fintype.card (Vertex l)+1)
  rw [layer_ends] at he
  exact he.acyclic

end Corners
end SharpPeriods.Subcover
