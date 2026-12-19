module

public import PeriodHartshorne.Realization
public import PeriodHartshorne.Present

@[expose] public section

/-!
# The two parts of the completed differential

The operators on completed forms are linear over
the base. The sign of a column makes the signed
vertical map anticommute with the horizontal map.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Hartshorne.Algebras

variable {G : Diagram.Shape} {K : Type} [CommRing K]
    (R : Algebras G K) (n : ℕ) (i j : G.Node) (e : G.Edge i j)

def next : R.Space n i →ₗ[K] R.Space (n+1) i where
  toFun := differentiate K (R.ideal i) n
  map_add' := (differentiate K (R.ideal i) n).map_add
  map_smul' c x := by
    simpa only [IsScalarTower.algebraMap_smul,RingHom.id_apply] using constant_scale x c

def act : R.Space n i →ₗ[K] R.Space n j where
  toFun := R.forward n i j e
  map_add' := (R.forward n i j e).map_add
  map_smul' c x := by
    have he := transfer_scale (R.map i j e) (R.along i j e) x (algebraMap K (R.ring i) c)
    simpa only [AlgHom.commutes,IsScalarTower.algebraMap_smul,RingHom.id_apply,forward] using he

def edge : R.Space n i →ₗ[K] R.Space n j := ∑ e, R.weight i j e • R.act n i j e

theorem edge_apply (x : R.Space n i) :
    R.edge n i j x = ∑ e, R.weight i j e • R.act n i j e x := by simp [edge]

theorem edge_zero (h : G.level j ≠ G.level i+1) : R.edge n i j = 0 :=
  Finset.sum_eq_zero (fun f _ => (h (G.order i j f)).elim)

theorem commute_act (x : R.Space n i) : R.act (n+1) i j e (R.next n i x) = R.next n j (R.act n i j e x) :=
  commute (R.map i j e) (R.along i j e) x

theorem commute_edge (x : R.Space n i) : R.edge (n+1) i j (R.next n i x) = R.next n j (R.edge n i j x) := by
  simp only [edge_apply,map_sum,map_smul,commute_act]

def twist (K : Type) [CommRing K] (i : G.Node) := (-1:K)^(G.level i)

theorem sign_eq : R.sign i = algebraMap K (R.ring i) (twist K i) := by simp [sign,twist]

theorem flip (x : R.Space n i) : R.edge n i j (twist K i • x) = -(twist K j • R.edge n i j x) := by
  by_cases h : G.level j = G.level i+1
  · rw [map_smul,show twist K j = -twist K i by simp [twist,h,pow_succ],neg_smul,neg_neg]
  · simp [R.edge_zero n i j h]

theorem next_next (x : R.Space n i) : R.next (n+1) i (R.next n i x) = 0 := differentiate_squared x

def H : R.Cochain →ₗ[K] R.Cochain where
  toFun u n j := ∑ i, R.edge n i j (u n i)
  map_add' x y := by funext n i; simp [Finset.sum_add_distrib]
  map_smul' c x := by funext n i; simp [Finset.smul_sum]

def V : R.Cochain →ₗ[K] R.Cochain where
  toFun u n i := twist K i • R.vertical i u n
  map_add' x y := by
    funext n i
    cases n <;> simp [vertical,smul_add]
  map_smul' c x := by
    funext n i
    cases n with
    | zero => simp [vertical]
    | succ n =>
      change twist K i • R.next n i (c • x n i) = c • twist K i • R.next n i (x n i)
      rw [map_smul,smul_comm]

theorem H_apply (u : R.Cochain) : R.H u n j = ∑ i, R.edge n i j (u n i) := rfl

theorem V_zero (u : R.Cochain) : R.V u 0 i = 0 := smul_zero _

theorem V_succ (u : R.Cochain) : R.V u (n+1) i = twist K i • R.next n i (u n i) := rfl

def D := R.V + R.H

theorem D_eq (u : R.Cochain) : R.D u = R.diff u := by
  funext n i
  change twist K i • R.vertical i u n + R.H u n i = _
  simp only [diff,horizontal,H_apply,edge_apply,sign_eq,scalar,IsScalarTower.algebraMap_smul]
  rfl

theorem V_squared (u : R.Cochain) : R.V (R.V u) = 0 := by
  funext n i
  cases n with
  | zero => exact R.V_zero _ _
  | succ n => cases n <;> simp only [V_succ,V_zero,map_zero,map_smul,next_next,smul_zero,Pi.zero_apply]

theorem HV (u : R.Cochain) : R.H (R.V u) = -R.V (R.H u) := by
  funext n i
  cases n with
  | zero => simp only [H_apply,V_zero,Pi.neg_apply,neg_zero,map_zero,Finset.sum_const_zero]
  | succ n => simp only [Pi.neg_apply,H_apply,V_succ,flip,commute_edge,map_sum,Finset.smul_sum,Finset.sum_neg_distrib]

end SharpPeriods.Hartshorne.Algebras

end

/-!
## Formal cancellation of ring maps

Here the cancellation is on the ambient algebra
maps. It implies that the completed diagram
differential squares to zero in every degree.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Hartshorne.Algebras

variable {G : Diagram.Shape} {K : Type} [CommRing K]
    (R : Algebras G K) (n : ℕ) (i j : G.Node)

def Cancel : Prop :=
  ∀ i j, ∑ t, ∑ e : G.Edge t j, ∑ f : G.Edge i t,
    Finsupp.single ((R.map t j e).comp (R.map i t f)) (R.weight t j e * R.weight i t f) = 0

def transported (x : R.Space n i) (f : R.ring i →ₐ[K] R.ring j) : R.Space n j :=
  if h : R.ideal i ≤ (R.ideal j).comap f then transfer f h n x else 0

theorem transported_eq (x : R.Space n i) (t : G.Node) (e : G.Edge t j) (f : G.Edge i t) :
    R.transported n i j x ((R.map t j e).comp (R.map i t f)) =
      R.act n t j e (R.act n i t f x) := by
  have h : R.ideal i ≤ (R.ideal j).comap ((R.map t j e).comp (R.map i t f)) :=
    fun _ hx => R.along t j e (R.along i t f hx)
  rw [transported,dite_eq_left h]
  exact transfer_comp (R.map i t f) (R.along i t f) (R.map t j e) (R.along t j e) h x

theorem through (h : R.Cancel) (x : R.Space n i) :
    ∑ t, R.edge n t j (R.edge n i t x) = 0 := by
  have he := congrArg (Finsupp.linearCombination K (R.transported n i j x)) (h i j)
  simp only [map_sum,Finsupp.linearCombination_single,map_zero,transported_eq] at he
  rw [← he]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [edge_apply]
  simp only [edge_apply,map_sum,map_smul,Finset.smul_sum,smul_smul]

theorem H_squared (h : R.Cancel) (u : R.Cochain) : R.H (R.H u) = 0 := by
  funext n j
  simp only [H_apply,map_sum,Pi.zero_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => R.through n i j h _

theorem squared (h : R.Cancel) (u : R.Cochain) : R.D (R.D u) = 0 := by
  simp only [D,LinearMap.add_apply,map_add,V_squared,H_squared _ h,HV,add_zero,zero_add]
  exact neg_add_cancel _

def grade (k : ℕ) : Submodule K R.Cochain where
  carrier := {u | ∀ n i, n+G.level i ≠ k → u n i = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy n i h := by simp [hx n i h,hy n i h]
  smul_mem' _ _ hx n i h := by simp [hx n i h]

theorem raises {k : ℕ} {u : R.Cochain} (hu : u ∈ R.grade k) : R.D u ∈ R.grade (k+1) := by
  intro n j hn
  change R.V u n j + R.H u n j = 0
  have hv : R.V u n j = 0 := by
    cases n with
    | zero => exact R.V_zero _ _
    | succ n => rw [V_succ,hu n j (by omega),map_zero,smul_zero]
  rw [hv,zero_add,H_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases he : G.level j = G.level i+1
  · rw [hu n i (by omega),map_zero]
  · rw [R.edge_zero _ _ _ he,LinearMap.zero_apply]

def cycles (k : ℕ) := R.grade k ⊓ R.D.ker

def boundaries : ℕ → Submodule K R.Cochain
  | 0 => ⊥
  | k+1 => (R.grade k).map R.D

theorem complex (h : R.Cancel) (k : ℕ) : R.boundaries k ≤ R.cycles k := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨R.raises hx,R.squared h x⟩

theorem isClosed {k : ℕ} {u : R.Cochain} (h : u ∈ R.cycles k) : R.Closed k u := by
  intro n j _
  rw [← R.D_eq,show R.D u = 0 from h.2]
  rfl

end SharpPeriods.Hartshorne.Algebras

end

/-!
## Periods of completed algebraic cocycles

The cost is relative to a finite jet representative.
Qualitative inclusion needs no prior size estimate
for that representative.
-/

noncomputable section

set_option autoImplicit false

open SharpLN.LN Set SharpPeriods.Cycles.Size SharpPeriods.Boxes SharpLN.Filtration
open scoped Classical

namespace SharpPeriods.Hartshorne

variable {a b m N r : ℕ} {Z : Diagram.Branch b a m N r} {L : Assignment}

def Given : Diagram.DataClass := fun {_ a _ N _} Z =>
  ∃ P : Presentation a, P.Bounded N ∧ Z.pairing = P.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ P.used

def Formal : Diagram.DataClass := fun {_ a _ _ _} Z =>
  ∃ P : Presentation a, P.realization.Semialgebraic ∧ Z.pairing = P.pairing ∧ ∀ y ∈ Z.domain, suffix y ∈ P.used

theorem Given.admits (h : Given Z) : Diagram.Charted.Admits 1 Z := by
  obtain ⟨P,hp,he,hu⟩ := h
  unfold Diagram.Charted.Admits
  rw [he]
  exact ⟨hp.input,fun y hy => hp.computes (hu y hy)⟩

def resize (Z : Diagram.Branch b a m N r) (d : ℕ) : Diagram.Branch b a m (max N d) r :=
  { Z with dimension := Z.dimension.trans (le_max_left _ _) }

theorem Formal.given (h : Formal Z) : ∃ d, Given (resize Z d) := by
  obtain ⟨P,hp,he,hu⟩ := h
  obtain ⟨d,hd⟩ := P.bounds hp
  exact ⟨d,P,hd _ (le_max_right _ _),he,hu⟩

theorem Given.definable (h : Given Z) (hL : Converse.Integrals L) : Converse.Def L Z.graph :=
  h.admits.definable hL

theorem Formal.definable (h : Formal Z) (hL : Converse.Integrals L) : Converse.Def L Z.graph := by
  obtain ⟨d,hd⟩ := h.given
  exact hd.definable hL

theorem included (hL : Converse.Integrals L) (K : ℕ → ℕ) :
    Converse.Included (Diagram.Periods Formal K) L := by
  apply Converse.of_atoms
  intro n S F D hZ
  cases hZ with
  | graph Z he => exact he.definable hL

attribute [local irreducible] Counts.upper levelZero height

theorem Given.price (h : Given Z) : Z.Price (Counts.upper 582 N) := h.admits.cost Witness.integrals_verified

theorem Given.price_format (h : Given Z) : Z.Price (periodFormat N) :=
  h.price.widen (Counts.budget (by omega : 582 ≤ 2^20+N))

theorem Formal.price (h : Formal Z) : ∃ d, Z.Price (Counts.upper 582 d) := by
  obtain ⟨d,hd⟩ := h.given
  exact ⟨max N d,hd.price⟩

theorem periods_of {K : ℕ → ℕ} (hp : Primrec K) (hm : Monotone K)
    (hk : ∀ n, Counts.upper 582 n ≤ K n) : Diagram.Conclusion Given K := by
  refine Diagram.conclusion hp hm (fun N => ?_) (fun _ _ _ N _ _ he => he.price.widen (hk N))
  exact (by omega : N+1 ≤ 2^20+N) |>.trans ((Counts.initial _ N).trans (hk N))

theorem periods_small : Diagram.Conclusion Given (Counts.upper 582) :=
  periods_of (Counts.upper_pr _) (Counts.upper_mono _) (fun _ => le_rfl)

theorem periods : Diagram.Conclusion Given periodFormat :=
  periods_of periodFormat_primrec periodFormat_mono (fun n => Counts.budget (by omega : 582 ≤ 2^20+n))

end SharpPeriods.Hartshorne