module

public import PeriodAffineDescent.Patches
public import PeriodKoszul.Exact
public import PeriodLeray.Rows
public import PeriodSubcover.Block

@[expose] public section

/-! # Two commuting differentials on the augmented system of local complexes -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.AffineDescent.Patches

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A : Covering l K}
    {ι : Type} [LinearOrder ι] (P : Patches A ι)

abbrev Total := ∀ S : Finset ι, (P.localize S).cochains.Cochain

def D : P.Total →+ P.Total where
  toFun w S := (P.localize S).cochains.D (w S)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def delta : P.Total →+ P.Total where
  toFun w S := ∑ i ∈ S,Koszul.sign S i • (P.deepen (Finset.erase_subset i S)).total (w (S.erase i))
  map_zero' := by funext S;simp only [Pi.zero_apply,map_zero,smul_zero,Finset.sum_const_zero]
  map_add' _ _ := by funext S;simp only [Pi.add_apply,map_add,zsmul_add,Finset.sum_add_distrib]

variable (w : P.Total) (S : Finset ι)

omit [LinearOrder ι] in
theorem D_apply : P.D w S = (P.localize S).cochains.D (w S) := rfl

theorem delta_apply : P.delta w S = ∑ i ∈ S,Koszul.sign S i • (P.deepen (Finset.erase_subset i S)).total (w (S.erase i)) := rfl

theorem delta_zero : P.delta w ∅ = 0 := by rw [delta_apply,Finset.sum_empty]

theorem commute : P.delta (P.D w) = P.D (P.delta w) := by
  funext S
  simp only [D_apply,delta_apply,map_sum,map_zsmul,Hom.total_D]

omit [LinearOrder ι] in
theorem D_square : P.D (P.D w) = 0 :=
  funext fun S => (P.localize S).cochains.squared (P.localize S).cancel (w S)

abbrev row (n : ℕ) (i : Index l) := Koszul.Formal (A.ideal i) (DeRham.Omega K (A.ring i) n) (P.val i)

def read (n : ℕ) (i : Index l) : P.row n i := fun S => ((P.sections S i).complete n).symm (w S n i)

omit [LinearOrder ι] in
theorem read_zero (n : ℕ) (i : Index l) : P.read 0 n i = 0 := funext fun _ => map_zero _

omit [LinearOrder ι] in
theorem ext {v w : P.Total} (he : ∀ n i, P.read v n i = P.read w n i) : v = w :=
  funext fun S => funext fun n => funext fun i => ((P.sections S i).complete n).symm.injective (congrFun (he n i) S)

theorem read_delta (n : ℕ) (i : Index l) : P.read (P.delta w) n i = Koszul.completed _ _ _ (P.read w n i) := by
  funext S
  apply ((P.sections S i).complete n).injective
  change ((P.sections S i).complete n) (((P.sections S i).complete n).symm (P.delta w S n i)) =
    ((P.sections S i).complete n)
      (∑ j ∈ S, Koszul.sign S j • AdicCompletion.map (A.ideal i)
        (Koszul.Away.restrict _ (Koszul.prod_sub (P.val i) (Finset.erase_subset j S))) (P.read w n i (S.erase j)))
  rw [AddEquiv.apply_symm_apply,delta_apply,map_sum]
  simp only [Finset.sum_apply,Pi.smul_apply,Hom.total_apply,map_zsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← P.edge (Finset.erase_subset j S) i n,read,AddEquiv.apply_symm_apply]

theorem delta_square [Fintype ι] : P.delta (P.delta w) = 0 := by
  refine P.ext fun n i => ?_
  rw [read_delta,read_delta,Koszul.completed_square,read_zero]

end SharpPeriods.AffineDescent.Patches


end

/-! # Exactness of the augmented system in each total degree -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.AffineDescent.Patches

variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A : Covering l K}
    {ι : Type} (P : Patches A ι) (U : Set (Index l)) (k : ℕ)

def degree : Submodule K P.Total where
  carrier := {w | ∀ S, w S ∈ supported (P.localize S) U ⊓ (P.localize S).cochains.grade k}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy S := Submodule.add_mem _ (hx S) (hy S)
  smul_mem' c _ hx S := Submodule.smul_mem _ c (hx S)

variable {P U k} {u : P.Total} (h : u ∈ P.degree U k)

include h in
theorem D_degree (e : Upper U) : P.D u ∈ P.degree U (k+1) := fun S =>
  ⟨e.d (h S).1,((P.localize S).cochains.complex (P.localize S).cancel (k+1) ⟨u S,(h S).2,rfl⟩).1⟩

variable [LinearOrder ι]

include h in
theorem delta_degree : P.delta u ∈ P.degree U k := by
  intro S
  rw [delta_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  let g := P.deepen (Finset.erase_subset i S)
  rw [← Int.cast_smul_eq_zsmul K]
  exact Submodule.smul_mem _ _ ⟨Subcover.transfer_supp g (h _).1,g.graded k (h _).2⟩

variable [Fintype ι] (hc : P.Covers) (he : P.delta u = 0)

include h hc he in
theorem solve_row (n : ℕ) (i : Index l) :
    ∃ x : P.row n i, Koszul.completed _ _ _ x = P.read u n i ∧
      (i ∉ U ∨ n+(shape l).level i ≠ k → x = 0) := by
  by_cases hn : i ∉ U ∨ n+(shape l).level i ≠ k
  · have hy (S : Finset ι) : u S n i = 0 := hn.elim ((h S).1 n i) ((h S).2 n i)
    refine ⟨0,?_ ,fun _ => rfl⟩
    rw [map_zero]
    funext S
    simp only [read,hy,map_zero,Pi.zero_apply]
  have hy : P.read u n i ∈ (Koszul.completed (A.ideal i) (DeRham.Omega K (A.ring i) n) (P.val i)).ker := by
    change Koszul.completed _ _ _ (P.read u n i) = 0
    rw [← read_delta,he,read_zero]
  rw [Koszul.completed_affine _ _ _ (hc i)] at hy
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,hx,fun g => (hn g).elim⟩

include h hc he in
theorem solve : ∃ x ∈ P.degree U k, P.delta x = u := by
  choose y hy hz using solve_row h hc he
  let x : P.Total := fun S n i => (P.sections S i).complete n (y n i S)
  have hx (n i) : P.read x n i = y n i := funext fun S => ((P.sections S i).complete n).symm_apply_apply _
  refine ⟨x,fun S => ⟨fun n i hi => ?_,fun n i hi => ?_⟩,P.ext (fun n i => ?_)⟩
  · simp only [x,hz _ _ (Or.inl hi),Pi.zero_apply,map_zero]
  · simp only [x,hz _ _ (Or.inr hi),Pi.zero_apply,map_zero]
  rw [read_delta,hx,hy]

end SharpPeriods.AffineDescent.Patches


end

/-! # Descent from the nonempty principal intersections -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.AffineDescent.Patches

variable {l k : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] {A : Covering l K}
    {ι : Type} (P : Patches A ι) (U : Set (Index l))

def Local := ∀ S ≠ ∅, Acyclic (P.localize S) U

variable {P U} (h : P.Local U) {u : P.Total}

include h in
theorem primitive (hu : u ∈ P.degree U k) (hc : P.D u = 0) (he : u ∅ = 0) :
    ∃ x ∈ P.degree U k.pred, (k = 0 → x = 0) ∧ P.D x = u := by
  have hf (S : Finset ι) : ∃ x ∈ supported (P.localize S) U, x ∈ (P.localize S).cochains.grade k.pred ∧
      (k = 0 → x = 0) ∧ (P.localize S).cochains.D x = u S := by
    by_cases hs : S = ∅
    · subst S
      exact ⟨0,Submodule.zero_mem _,Submodule.zero_mem _,fun _ => rfl,(map_zero _).trans he.symm⟩
    exact h S hs k (u S) (hu S).1 ⟨(hu S).2,congrFun hc S⟩
  choose x hx hg hz he' using hf
  exact ⟨x,fun S => ⟨hx S,hg S⟩,fun hk => funext fun S => hz S hk,funext he'⟩

variable [LinearOrder ι] [Fintype ι] (hp : P.Covers) (e : Upper U)

include h hp e in
theorem decompose (hu : u ∈ P.degree U k) (hc : P.delta (P.D u) = 0) :
    ∃ x ∈ P.degree U k.pred, (k = 0 → x = 0) ∧ ∃ y ∈ P.degree U k, u = P.D x + P.delta y := by
  induction k generalizing u with
  | zero =>
    obtain ⟨v,_,hv,hz⟩ := primitive h (delta_degree hu) ((P.commute u).symm.trans hc) (P.delta_zero u)
    rw [hv rfl,map_zero] at hz
    obtain ⟨y,hy,he⟩ := solve hu hp hz.symm
    exact ⟨0,Submodule.zero_mem _,fun _ => rfl,y,hy,by rw [map_zero,zero_add,he]⟩
  | succ k ih =>
    obtain ⟨v,hv,_,hz⟩ := primitive h (delta_degree hu) ((P.commute u).symm.trans hc) (P.delta_zero u)
    have hq : P.delta (P.D v) = 0 := by rw [hz,delta_square]
    obtain ⟨a,_,_,x,hx,ha⟩ := ih hv hq
    have ht : P.delta (u-P.D x) = 0 := by rw [map_sub,commute,← hz,ha,map_add,D_square,zero_add,sub_self]
    obtain ⟨y,hy,he⟩ := solve (Submodule.sub_mem _ hu (D_degree hx e)) hp ht
    exact ⟨x,hx,fun h' => (Nat.succ_ne_zero _ h').elim,y,hy,by rw [he,add_sub_cancel]⟩

include h hp e in
theorem augment : Acyclic (P.localize ∅) U := by
  intro k u hu hc
  let v : P.Total := Pi.single ∅ u
  have hv : v ∈ P.degree U k := by
    intro S
    by_cases hs : S = ∅
    · subst S
      rw [show v ∅ = u from Pi.single_eq_same ..]
      exact ⟨hu,hc.1⟩
    rw [show v S = 0 from Pi.single_eq_of_ne hs _]
    exact Submodule.zero_mem _
  have he : P.D v = 0 := by
    funext S
    rw [D_apply]
    by_cases hs : S = ∅
    · subst S
      rw [show v ∅ = u from Pi.single_eq_same ..]
      exact hc.2
    rw [show v S = 0 from Pi.single_eq_of_ne hs _,map_zero]
    rfl
  obtain ⟨x,hx,h₀,y,_,hd⟩ := decompose h hp e hv (by rw [he,map_zero])
  refine ⟨x ∅,(hx ∅).1,(hx ∅).2,fun hk => congrFun (h₀ hk) ∅,?_⟩
  have hg := congrFun hd ∅
  simpa only [v,Pi.single_eq_same,Pi.add_apply,D_apply,delta_zero,add_zero] using hg.symm

include h hp e in
theorem descent [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra ℂ (A.ring i)]
    [∀ i, IsScalarTower ℂ K (A.ring i)] [∀ i, Algebra.FormallySmooth K (A.ring i)] :
    Acyclic A U :=
  (Subcover.independent e (P.into ∅) P.closed_empty (Hom.id _) Hom.closed_id).mpr (augment h hp e)

end SharpPeriods.AffineDescent.Patches
