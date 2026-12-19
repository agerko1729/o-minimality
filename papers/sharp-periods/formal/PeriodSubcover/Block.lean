module

public import PeriodSubcover.Cap

@[expose] public section

/-! # Relative supported acyclicity -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A : Covering l K)
    (U W : Set (Index l)) (k : ℕ) (u : A.cochains.Cochain)

def Relative := ∀ k, ∀ u ∈ supported A U, u ∈ A.cochains.grade k → A.cochains.D u ∈ supported A W →
  ∃ x ∈ supported A U, Before A k x ∧ u-A.cochains.D x ∈ supported A W

def mask : A.cochains.Cochain := fun n i => if i ∈ U then u n i else 0

theorem mask_supp : mask A U u ∈ supported A U := fun _ _ h => ite_eq_right h

theorem mask_grade (h : u ∈ A.cochains.grade k) : mask A U u ∈ A.cochains.grade k :=
  fun n i hi => by simp only [mask,h n i hi,ite_self]

theorem mask_sub : u - mask A U u ∈ supported A Uᶜ := by
  intro n i hi
  rw [Pi.sub_apply,Pi.sub_apply,mask,ite_eq_left (not_not.mp hi),sub_self]

variable {A U W k u} (s : Upper W)

theorem before_iff : Before A k u ↔ u ∈ A.cochains.grade k.pred ∧ (k = 0 → u = 0) := by
  refine ⟨fun h => ⟨h.grade,h.zero⟩,fun ⟨h,hz⟩ n i hi => ?_⟩
  cases k with
  | zero => rw [hz rfl];rfl
  | succ k => exact h n i (by rw [Nat.pred_succ]; omega)

theorem transfer_supp {B : Covering l K} (g : Hom A B) (h : u ∈ supported A U) :
    g.total u ∈ supported B U := fun n i hi => by rw [Hom.total_apply,h n i hi,map_zero]

theorem support_lift {x : (cap A s).cochains.Cochain} (hx : x ∈ supported (cap A s) U)
    (hg : x ∈ (cap A s).cochains.grade k) :
    ∃ y ∈ supported A U, y ∈ A.cochains.grade k ∧ (remove A s).total y = x := by
  obtain ⟨y,hy,he⟩ := lift s A hg
  refine ⟨mask A U y,mask_supp A U y,mask_grade _ _ _ _ hy,funext fun n => funext fun i => ?_⟩
  rw [Hom.total_apply,mask]
  by_cases hi : i ∈ U
  · rw [ite_eq_left hi]
    exact congrFun (congrFun he n) i
  rw [ite_eq_right hi,map_zero,hx n i hi]

theorem relative_iff : Relative A U W ↔ Acyclic (cap A s) U := by
  let f := remove A s
  constructor
  · intro h k x hx hg
    obtain ⟨y,hy,hg',he⟩ := support_lift s hx hg.1
    have hv : A.cochains.D y ∈ supported A W := (kernel s A _).mp (by rw [Hom.total_D,he];exact hg.2)
    obtain ⟨v,ht,hb,hd⟩ := h k y hy hg' hv
    refine ⟨f.total v,transfer_supp f ht,f.graded _ hb.grade,fun hk => by rw [hb.zero hk,map_zero],?_⟩
    have hf := (kernel s A _).mpr hd
    rw [map_sub,he,Hom.total_D,sub_eq_zero] at hf
    exact hf.symm
  intro h k u hu hg hd
  have hv : f.total u ∈ (cap A s).cochains.cycles k :=
    ⟨f.graded k hg,(f.total_D u).symm.trans ((kernel s A _).mpr hd)⟩
  obtain ⟨v,ht,hy,hz,he⟩ := h _ _ (transfer_supp f hu) hv
  by_cases hk : k = 0
  · rw [hz hk,map_zero] at he
    exact ⟨0,Submodule.zero_mem _,fun _ _ _ => rfl,by rw [map_zero,sub_zero];exact (kernel s A _).mp he.symm⟩
  obtain ⟨x,hx,hx',hg'⟩ := support_lift s ht hy
  refine ⟨x,hx,before_iff.mpr ⟨hx',fun e => (hk e).elim⟩,(kernel s A _).mp ?_⟩
  rw [map_sub,Hom.total_D,hg',he,sub_self]

variable (hU : Upper U) {B C : Covering l K}
    [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)] [∀ i, Algebra.FiniteType K (C.ring i)]
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] [∀ i, Algebra.FormallySmooth K (B.ring i)]
    [∀ i, Algebra ℂ (C.ring i)] [∀ i, IsScalarTower ℂ K (C.ring i)] [∀ i, Algebra.FormallySmooth K (C.ring i)]

include hU s in
theorem relative_comparison (p : Hom B A) (hp : p.Closed) (q : Hom C A) (hq : q.Closed) :
    Relative B U W ↔ Relative C U W := by
  rw [relative_iff s,relative_iff s]
  exact independent hU (onCap s p) (cap_closed s p hp) (onCap s q) (cap_closed s q hq)

end SharpPeriods.Subcover


end

/-! # Local comparison of a subquotient of the total complex -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Hartshorne
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A B : Covering l K) (U W : Set (Index l))

structure Block where
  cell : ∀ n i, A.cochains.Space n i →ₗ[K] B.cochains.Space n i
  bijective : ∀ n i, i ∈ U → i ∉ W → Bijective (cell n i)
  vertical : ∀ n i, i ∈ U → i ∉ W → ∀ x, cell (n+1) i (A.cochains.next n i x) = B.cochains.next n i (cell n i x)
  horizontal : ∀ n i j, i ∈ U → j ∉ W → Le i j →
    ∀ x, cell n j (Refinement.res A n i j x) = Refinement.res B n i j (cell n i x)

namespace Block

variable {A B U W} (T : Block A B U W) (hU : Upper U) (hW : Upper W)

def total : A.cochains.Cochain →ₗ[K] B.cochains.Cochain where
  toFun u n i := T.cell n i (u n i)
  map_add' x y := by funext n i; exact (T.cell n i).map_add _ _
  map_smul' b x := by funext n i; exact (T.cell n i).map_smul _ _

theorem value (u : A.cochains.Cochain) (n : ℕ) (i : Index l) : T.total u n i = T.cell n i (u n i) := rfl

variable {u : A.cochains.Cochain}

theorem support {S : Set (Index l)} (hu : u ∈ supported A S) : T.total u ∈ supported B S :=
  fun n i hi => by rw [value,hu _ _ hi,map_zero]

theorem detect (hu : u ∈ supported A U) (hd : T.total u ∈ supported B W) : u ∈ supported A W := by
  intro n i hi
  by_cases he : i ∈ U
  · exact (T.bijective n i he hi).1 ((hd n i hi).trans (map_zero _).symm)
  exact hu n i he

include hU in
theorem comm (hu : u ∈ supported A U) :
    T.total (A.cochains.D u) - B.cochains.D (T.total u) ∈ supported B W := by
  intro n j hj
  change T.cell n j (A.cochains.D u n j) - B.cochains.D (T.total u) n j = 0
  by_cases h : j ∈ U
  swap
  · rw [hU.d hu n j h,map_zero,hU.d (T.support hu) n j h,sub_self]
  rw [sub_eq_zero]
  change T.cell n j (A.cochains.V u n j + A.cochains.H u n j) = B.cochains.V (T.total u) n j + B.cochains.H (T.total u) n j
  rw [map_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · cases n with
    | zero => simp only [Algebras.V_zero,map_zero]
    | succ n => simp only [Algebras.V_succ,map_smul,value,T.vertical n j h hj]
  simp only [Algebras.H_apply,map_sum,value]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ U
  swap
  · simp only [hu n i hi,map_zero]
  simp only [Refinement.edge,LinearMap.smul_apply,map_smul]
  by_cases he : Adj i j
  · rw [T.horizontal n i j hi hj he.subset]
  simp only [coefficient_zero he,map_zero,zero_smul]

theorem lift {k : ℕ} {x : B.cochains.Cochain} (hx : x ∈ supported B U) (hb : Before B k x) :
    ∃ y ∈ supported A U, Before A k y ∧ T.total y-x ∈ supported B W := by
  have he (n : ℕ) (i : Index l) : ∃ y : A.cochains.Space n i,
      (i ∉ U → y = 0) ∧ (n+(shape l).level i+1 ≠ k → y = 0) ∧ (i ∉ W → T.cell n i y = x n i) := by
    by_cases hi : i ∈ U
    swap
    · exact ⟨0,fun _ => rfl,fun _ => rfl,fun _ => (map_zero _).trans (hx n i hi).symm⟩
    by_cases hw : i ∈ W
    · exact ⟨0,fun _ => rfl,fun _ => rfl,fun h => (h hw).elim⟩
    obtain ⟨y,hy⟩ := (T.bijective n i hi hw).2 (x n i)
    exact ⟨y,fun h => (h hi).elim,fun h => (T.bijective n i hi hw).1 (by rw [map_zero,hy,hb _ _ h]),fun _ => hy⟩
  choose y hy hg he' using he
  exact ⟨y,hy,hg,fun n i hi => sub_eq_zero.mpr (he' n i hi)⟩

include T hU hW in
theorem reflect (h : Relative B U W) : Relative A U W := by
  intro k x hx hg hd
  have hz : B.cochains.D (T.total x) ∈ supported B W := by
    simpa only [sub_sub_cancel] using Submodule.sub_mem _ (T.support hd) (T.comm hU hx)
  obtain ⟨y,hy,hb,he⟩ := h k _ (T.support hx) (fun n i hi => by rw [value,hg n i hi,map_zero]) hz
  obtain ⟨v,hv,hg',he'⟩ := T.lift hy hb
  refine ⟨v,hv,hg',T.detect (Submodule.sub_mem _ hx (hU.d hv)) ?_⟩
  have hc := Submodule.sub_mem _ (Submodule.sub_mem _ he (hW.d he')) (T.comm hU hv)
  rw [map_sub] at hc ⊢
  convert hc using 1
  abel

end Block
end SharpPeriods.Subcover


end

/-! # Local equivalence on relative cochain complexes -/

noncomputable section
set_option autoImplicit false
open Set Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Leray SharpPeriods.Hartshorne
open scoped Classical
namespace SharpPeriods.Subcover

variable {l : ℕ} {K : Type} [CommRing K] [Algebra ℂ K] (A B : Covering l K) (U W : Set (Index l))

namespace Block

variable {A B U W} (T : Block A B U W) (hU : Upper U) (hW : Upper W)

include T hU hW in
theorem preserve (h : Relative A U W) : Relative B U W := by
  intro k x hx hg hd
  have hb : Before B (k+1) x := before_iff.mpr ⟨hg,fun hz => (Nat.succ_ne_zero _ hz).elim⟩
  obtain ⟨v,hv,he,hf⟩ := T.lift hx hb
  have hc : A.cochains.D v ∈ supported A W := by
    apply T.detect (hU.d hv)
    have hz := Submodule.add_mem _ (T.comm hU hv) (Submodule.add_mem _ (hW.d hf) hd)
    rwa [map_sub,sub_add_cancel,sub_add_cancel] at hz
  obtain ⟨w,hw,hb',hz⟩ := h k v hv he.grade hc
  refine ⟨T.total w,T.support hw,fun n i hi => by rw [value,hb' n i hi,map_zero],?_⟩
  have hp := Submodule.sub_mem _ (Submodule.add_mem _ (T.support hz) (T.comm hU hw)) hf
  rw [map_sub] at hp
  convert hp using 1
  abel

include T hU hW in
theorem equivalent : Relative A U W ↔ Relative B U W := ⟨T.preserve hU hW,T.reflect hU hW⟩

end Block
end SharpPeriods.Subcover
