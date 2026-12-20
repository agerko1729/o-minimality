module

public import PeriodPureSubcover.Principal

@[expose] public section

/-! # Correcting a horizontal cochain at an omitted affine intersection -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureSubcover
open Cech AlgebraicPairs Embeddings Leray Hartshorne
variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A B : Covering l K}
  {U W : Set (Index l)}
open AffineDescent Subcover
variable {V : Finset (Vertex l)} {r : Index l}
theorem repeated (a : Vertex l) (g : Upper U) (hs : Splits {a} U) :
    Horizontal ((adding a).pull A) U := by
  have hc : PrincipalCorners ((adding a).pull A) {a} U := fun i _ _ => ⟨AffineDescent.repeated a i A⟩
  exact horizontal_of_rows (hc.exact.rows hs g)

omit [Algebra ℂ K] in
theorem plain_piece (g : PlainOrEmpty A) : PlainOrEmpty (piece A V r) := by
  intro i
  by_cases hi : i ∈ excess V r
  · exact Or.inr (cap_in _ _ _ hi)
  rw [cap_out _ _ _ hi]
  exact g _

omit [Algebra ℂ K] in
theorem plain_local {ι : Type} (P : Patches A ι) (g : PlainOrEmpty A) (S : Finset ι) :
    PlainOrEmpty (P.localize S) := by
  intro i
  rcases g i with h | h
  · left
    change (A.ideal i).map (P.includeRing S i) = ⊥
    rw [h,Ideal.map_bot]
  right
  change (A.ideal i).map (P.includeRing S i) = ⊤
  rw [h,Ideal.map_top]

/-- On each principal intersection a retained chart contains
the whole region, so adjoining that index repeats a vertex. -/
theorem piece_rows (g : PlainOrEmpty A) (t : Trivializations r A V) :
    Horizontal (piece A V r) (overSet V r) := by
  let P := pack A V r t.p
  have ha : PlainOrEmpty (piece A V r) := plain_piece g
  refine descent P ?_ (pack_covers _ _ _ _ t.cover) (over_upper V r) ha
  intro S hS
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
  let a := (t.chart i).val
  exact reflect (adjoin a (P.localize S)) (plain_local P ha S) (Fits.closed _ _ _ (t.fits i) hi)
    (repeated a (over_upper V r) (splits_one r a (t.chart i).prop))

/-- Relative horizontal acyclicity between two supports. -/
def RelativeH (A : Covering l K) (U W : Set (Index l)) :=
  ∀ k x, x ∈ supported A U → x ∈ A.cochains.grade k → A.cochains.H x ∈ supported A W →
  ∃ y ∈ supported A U, Before A k y ∧ x-A.cochains.H y ∈ supported A W

theorem remove_relative (s : Upper W) (g : Horizontal (cap A s) U) : RelativeH A U W := by
  intro k x hx hg hd
  let f := remove A s
  have he : (cap A s).cochains.H (f.total x) = 0 := (f.total_H x).symm.trans ((Subcover.kernel s A _).mpr hd)
  obtain ⟨y,hy,hy',ee⟩ := g k (f.total x) (transfer_supp _ hx) (f.graded _ hg) he
  by_cases eq : k = 0
  · refine ⟨0,Submodule.zero_mem _,fun _ _ _ => rfl,?_⟩
    rw [map_zero,sub_zero]
    exact (Subcover.kernel s A x).mp (ee.symm.trans (by rw [hy'.zero eq,map_zero]))
  obtain ⟨z,hz,hz',ez⟩ := support_lift s hy hy'.grade
  refine ⟨z,hz,before_iff.mpr ⟨hz',fun e => (eq e).elim⟩,(Subcover.kernel s A _).mp ?_⟩
  rw [map_sub,Hom.total_H,ez,ee,sub_self]

theorem block_comm (t : Subcover.Block A B U W) (s : Upper U) {x}
    (hx : x ∈ supported A U) :
    t.total (A.cochains.H x) - B.cochains.H (t.total x) ∈ supported B W := by
  intro n j hj
  change t.cell n j (A.cochains.H x n j) - B.cochains.H (t.total x) n j = 0
  by_cases h : j ∈ U
  swap
  · rw [s.horizontal hx n j h,map_zero,s.horizontal (t.support hx) n j h,sub_self]
  rw [sub_eq_zero]
  simp only [Algebras.H_apply,map_sum,Block.value]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ U
  swap
  · simp only [hx n i hi,map_zero]
  simp only [Refinement.edge,LinearMap.smul_apply,map_smul]
  by_cases he : Adj i j
  · rw [t.horizontal n i j hi hj he.subset]
  simp only [coefficient_zero he,map_zero,zero_smul]

theorem block_relative (t : Subcover.Block A B U W) (s : Upper U) (w : Upper W)
    (h : RelativeH B U W) : RelativeH A U W := by
  intro k x hx hg hd
  have hz : B.cochains.H (t.total x) ∈ supported B W := by
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ (t.support hd) (block_comm t s hx)
  obtain ⟨y,hy,hb,he⟩ := h k _ (t.support hx) (fun n i hi => by rw [Block.value,hg n i hi,map_zero]) hz
  obtain ⟨v,hv,hg',he'⟩ := t.lift hy hb
  refine ⟨v,hv,hg',t.detect (Submodule.sub_mem _ hx (s.horizontal hv)) ?_⟩
  have hc := Submodule.sub_mem _ (Submodule.sub_mem _ he (w.horizontal he')) (block_comm t s hv)
  rw [map_sub] at hc ⊢
  convert hc using 1
  abel

theorem corner (g : PlainOrEmpty A) (t : Trivializations r A V) :
    RelativeH A (overSet V r) (excess V r) :=
  block_relative ((retract V r).block A (over_upper V r) (excess_upper V r)) (over_upper V r)
    (excess_upper V r) (remove_relative _ (piece_rows g t))

end SharpPeriods.PureSubcover
