module

public import PeriodAffineDescent.Trivializations
public import PeriodSubcover.Model

@[expose] public section

/-! # Lifting the principal neighborhoods of one intersection -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent

variable {l : ℕ} {K : Type} [CommRing K] {ι : Type} (A : Covering l K)
    (V : Finset (Vertex l)) (r : Index l)

abbrev piece := cap ((retract V r).pull A) (excess_upper V r)

def pack (p : ι → A.ring r) : Patches (piece A V r) ι where
  val i a := A.restrict r _ (below V r (key V i)) (p a)
  comm i _ h a := DFunLike.congr_fun (A.comp r _ _ (below V r (key V i)) ((retract V r).mono h)) (p a)

theorem pack_covers (p : ι → A.ring r) (h : Ideal.span (Set.range p) ⊔ A.ideal r = ⊤) : (pack A V r p).Covers := by
  intro i
  have he : A.ideal r ≤ ((piece A V r).ideal i).comap (A.restrict r _ (below V r (key V i))) := by
    change A.ideal r ≤ (if i ∈ excess V r then ⊤ else A.ideal (node V r (key V i))).comap _
    split
    · rw [Ideal.comap_top];exact le_top
    exact A.along r _ _
  exact cover_map (A.restrict r _ (below V r (key V i))) _ _ he p h

variable {A V r} {B : Covering l K} (f : Hom B A)

abbrev comparison (V : Finset (Vertex l)) (r : Index l) : Hom (piece B V r) (piece A V r) :=
  onCap (excess_upper V r) ((retract V r).map f)

theorem comparison_closed (h : f.Closed) : (comparison f V r).Closed :=
  cap_closed _ _ ((retract V r).closed f h)

theorem pack_image (q : ι → B.ring r) (p : ι → A.ring r) (he : ∀ t, f.map r (q t) = p t) :
    (pack B V r q).image (comparison f V r) = pack A V r p := by
  have hi (i) (t) : ((pack B V r q).image (comparison f V r)).val i t = (pack A V r p).val i t :=
    (DFunLike.congr_fun (f.comm _ _ (below V r (key V i))).symm (q t)).trans (congrArg _ (he t))
  have aux (P Q : Patches (piece A V r) ι) (h : P.val = Q.val) : P = Q := by cases P;cases Q;cases h;rfl
  exact aux _ _ (funext fun i => funext fun t => hi i t)

variable (H : Trivializations r A V)

theorem Trivializations.near_at (t : Fin H.count) (i j : Index l) (h : Le r i) (e : Le i j)
    (he : j = addVertex (H.chart t).val i) : Near (A.restrict i j e) (A.restrict _ _ h (H.p t)) (A.ideal i) (A.ideal j) := by
  subst j
  exact H.near t i h

theorem Trivializations.fits (t : Fin H.count) : Fits (pack A V r H.p) (H.chart t).val t := by
  intro i
  let a := (H.chart t).val
  let R := retract V r
  let j := addVertex a i
  have hy := H.near_at t (R.index i) (R.index j) (below V r (key V i))
    (R.mono (add_le a i)) (retract_add a r (H.chart t).2 i)
  have he : j ∈ excess V r ↔ i ∈ excess V r := by
    unfold excess
    simp only [Set.mem_ofPred_eq,j,outside_add a i V (H.chart t).2]
  change Near (A.restrict (R.index i) (R.index j) _) _
    (if i ∈ excess V r then ⊤ else A.ideal (R.index i))
    (if j ∈ excess V r then ⊤ else A.ideal (R.index j))
  by_cases h : i ∈ excess V r
  · rw [ite_eq_left h,ite_eq_left (he.mpr h)]
    exact hy.covers
  rw [ite_eq_right h,ite_eq_right (mt he.mp h)]
  exact hy

end SharpPeriods.AffineDescent


end

/-! # Descent for embedding-independent cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Subcover
open scoped Classical
namespace SharpPeriods.AffineDescent

variable {l m : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FormallySmooth K (B.ring i)]
    {V : Finset (Vertex l)} {r : Index l} (H : Trivializations r A V)
    (q : Hom B A) (hq : q.Closed)

include H hq in
theorem Trivializations.acyclic : Corner B V r := by
  rw [corner_iff B]
  apply (relative_iff (excess_upper V r)).mpr
  choose p hp using fun a => (hq r).1 (H.p a)
  have hc : Ideal.span (Set.range p) ⊔ B.ideal r = ⊤ := by
    rw [(hq r).2]
    exact lift_cover (q.map r) (hq r).1 p _ hp _ H.cover
  apply principal_trivializations (over_upper V r) (comparison q V r) (comparison_closed q hq)
    (pack B V r p) (pack_covers B V r p hc)
  rw [pack_image q p _ hp]
  intro S hS
  obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  exact ⟨_,splits_one r (H.chart t).val (H.chart t).2,Fits.closed _ _ _ (H.fits t) ht⟩

def LocalCover (A : Covering l K) (f : Fin m → Fin l) :=
  ∀ r ∈ deleted f, Disjoint (setAt r) (kept f) → Nonempty (Trivializations r A (kept f))

variable (f : Fin m → Fin l) (hf : Injective f) (h : LocalCover A f)

include hf h hq in
theorem smooth (k : ℕ) : Bijective (Refinement.induced B f k) := by
  have he : Corners B (kept f) (deleted f) := fun i hi hd => (h i hi hd).some.acyclic q hq
  exact Leray.restriction B f hf (he.acyclic (upper f) (splits f)) k

include hf h in
theorem singular (k : ℕ) : Bijective (Subcover.restrict A f k) := by
  let Q := generators A
  exact via_corners A f Q hf (fun i hi hd => (h i hi hd).some.acyclic Q.π Q.closed) k

def equiv (k : ℕ) : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology (Refinement.shift A f) k :=
  LinearEquiv.ofBijective (Subcover.restrict A f k) (singular f hf h k)

end SharpPeriods.AffineDescent
