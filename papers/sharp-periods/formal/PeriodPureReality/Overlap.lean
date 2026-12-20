module

public import PeriodPureReality.Nodes

@[expose] public section

/-! # Gluing scalar primitives on the intersections of a Čech atlas. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PureReality
open Cech
variable {m : ℕ} {Y : Type} [TopologicalSpace Y] {U : Cover Y m} {A : Set Y}
  {D : Diagram.System (shape m)} (T : U.Atlas A D)

theorem initial {i : Index m} (hi : level i = 0) : ∃a,single a=i := by
  have h := level_eq i
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (show (setAt i).card=1 by omega)
  obtain ⟨v,hv,hv'⟩ := active i
  rw [hu,Finset.mem_singleton] at hv
  obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero hv'
  exact ⟨j,setAt_injective (by rw [setAt_single,hj,hv,hu])⟩

theorem lift (y : Y) : ∃i,level i=0 ∧ y∈range (T.map i) := by
  obtain ⟨a,ha⟩ := U.covers y
  exact ⟨single a,level_single a,by rw [T.image,U.intersection_single]; exact ha⟩

theorem embedding {i : Index m} (hi : level i=0) : Topology.IsOpenEmbedding (T.map i) := by
  obtain ⟨a,rfl⟩ := initial hi
  exact ⟨T.embedding _,by rw [T.image,U.intersection_single]; exact U.isOpen a⟩

def overlap (i j : Index m) := index (setAt i ∪ setAt j) ((active i).mono Finset.subset_union_left)

theorem overlap_image (i j : Index m) :
    range (T.map (overlap i j))=range (T.map i)∩range (T.map j) := by
  rw [T.image,T.image,T.image]
  ext y
  simp only [overlap,Cover.intersection,setAt_index,Finset.mem_union,mem_inter_iff,mem_ofPred_eq]
  exact ⟨fun p => ⟨fun a h => p a (.inl h),fun a h => p a (.inr h)⟩,
    fun p a h => h.elim (p.1 a) (p.2 a)⟩

theorem overlap_adj {i j : Index m} (hi : level i=0) (hj : level j=0) (e : i≠j) :
    Adj i (overlap i j) ∧ 0∉setAt (overlap i j) ∧
      (∀k,Adj k (overlap i j) → k=i ∨ k=j) := by
  obtain ⟨a,rfl⟩ := initial hi
  obtain ⟨b,rfl⟩ := initial hj
  let t := overlap (single a) (single b)
  have h : setAt t = {b.succ,a.succ} := by ext; simp [t,overlap,or_comm]
  have d : b≠a := fun h => e (congrArg single h.symm)
  have q : Adj (single a) t := ⟨b.succ,by simp [d],by rw [h,setAt_single]⟩
  refine ⟨q,?_,fun k p => ?_⟩
  · change 0∉setAt t
    rw [h]; simp [eq_comm]
  change Adj k t at p
  have o := p.order
  have s := q.order
  obtain ⟨c,rfl⟩ := initial (show level k=0 by omega)
  have r := p.subset (show c.succ∈setAt (single c) by simp)
  simp only [h,Finset.mem_insert,Finset.mem_singleton,Fin.succ_inj] at r
  exact r.symm.imp (congrArg single) (congrArg single)

theorem two {i j : Index m} (hi : level i=0) (hj : level j=0) (he : i≠j)
    (v : ∀k,(shape m).Edge k (overlap i j) → ℂ) (x y : ℂ)
    (hx : ∀a,v i a=x) (hy : ∀a,v j a=y) :
    (∑k,∑a,(shape m).weight k (overlap i j) a * v k a) =
      coefficient i (overlap i j)*x+coefficient j (overlap i j)*y := by
  let t := overlap i j
  let b := fun k => ∑a,(shape m).weight k t a * v k a
  have h : ∑k,b k = b i+b j := by
    rw [←Finset.sum_pair he]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun k _ e => Finset.sum_eq_zero fun a _ => ?_)
    exact (e (by simpa using (overlap_adj hi hj he).2.2 k (adj a))).elim
  change ∑k,b k=_
  rw [h]
  simp only [b,hx,hy,←Finset.sum_mul]
  exact congrArg₂ (fun a b : ℂ => a*x+b*y) (weight_sum i t) (weight_sum j t)


variable (f : ∀i,D.X i → ℂ)
def Compatible := ∀t (x : D.X t),
  (∑i,∑a:(shape m).Edge i t,(shape m).weight i t a * f i (D.map i t a x)).im=0

theorem agrees (h : Compatible f) {i j : Index m} (hi : level i=0) (hj : level j=0)
    (x : D.X i) (y : D.X j) (e : T.map i x = T.map j y) : (f i x).im = (f j y).im := by
  by_cases o : i=j
  · subst j
    rw [(T.embedding i).injective e]
  let t := overlap i j
  have ht := overlap_adj hi hj o
  have lift' : T.map i x ∈ range (T.map t) := by
    rw [overlap_image T i j]
    exact ⟨mem_range_self x,y,e.symm⟩
  obtain ⟨z,hz⟩ := lift'
  have co (k : Index m) (w : D.X k) (he : T.map t z = T.map k w) (a : (shape m).Edge k t) :
      f k (D.map k t a z) = f k w := by
    apply congrArg (f k)
    exact (T.embedding k).injective ((DFunLike.congr_fun (T.comm k t a) z).trans he)
  have he : (coefficient i t * f i x + coefficient j t * f j y).im=0 :=
    (congrArg Complex.im (two hi hj o (fun k a => f k (D.map k t a z)) _ _
      (co _ _ hz) (co _ _ (hz.trans e)))).symm.trans (h t z)
  have b : coefficient i t + coefficient j t=0 := by
    have a := two hi hj o (fun _ _ => 1) 1 1 (fun _ => rfl) (fun _ => rfl)
    simp only [mul_one] at a
    exact a.symm.trans (DeligneCech.level_one t (by rw [ht.1.order,hi]) ht.2.1)
  obtain ⟨a,ha,hb⟩ := ht.1
  rw [eq_neg_of_add_eq_zero_right b,coefficient_eq ha hb] at he
  rcases mul_self_eq_one_iff.mp (Cube.parity_sq (setAt i) a) with p|p
  · rw [p] at he
    simp only [one_mul,neg_one_mul,Complex.add_im,Complex.neg_im] at he
    linarith
  · rw [p] at he
    simp only [neg_neg,one_mul,neg_one_mul,Complex.add_im,Complex.neg_im] at he
    linarith

theorem glue (h : Compatible f) :
    ∃u : Y → ℝ, ∀i,level i=0 → ∀x : D.X i, u (T.map i x)=(f i x).im := by
  choose i hi x hx using lift T
  exact ⟨fun y => (f (i y) (x y)).im,fun j hj z => agrees T f h (hi _) hj _ _ (hx _)⟩

end SharpPeriods.PureReality
