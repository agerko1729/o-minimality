module

public import PeriodCochains.Comparison
public import PeriodCochains.Gluing

@[expose] public section

/-!
# Two open sets and the Mayer–Vietoris cone
-/

namespace SharpPeriods.Cochains

open Set Function SharpLN.LN Cycles Cycles.Chains AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Subdivision of chains and their homotopies in the same family
-/

section hStable

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {A B : Kind X}

def Stable (A : Kind X) : Prop := ∀ {n p} {c : Chain X n}, c ∈ A.space n →
  ∀ {v : Chain (Delta n) p}, v ∈ supports (Stokes.piecesAt (coordinates n) p) → action v c ∈ A.space p

theorem stable_active (f : C(X,RealSpace m)) (U : Set X) : Stable (active f U) := by
  intro n p c hc v hv
  have he : c ∈ supports (within U n) := fun _ h => (hc h).1
  have ht : c ∈ supports (tame f n) := fun _ h => (hc h).2
  rw [← Stokes.pieces_tame] at ht
  have hu := Stokes.action_at ht hv
  rw [Stokes.pieces_tame] at hu
  exact fun _ h => ⟨action_within _ he h,hu h⟩

theorem Stable.join' (a : Stable A) (b : Stable B) : Stable (join A B) := by
  intro n p c hc v hv
  refine apply_supported (action v) ?_ hc
  rintro σ (h | h)
  · exact fun _ h' => .inl (a (supported_atom h) hv h')
  · exact fun _ h' => .inr (b (supported_atom h) hv h')

theorem Stable.repeat (a : Stable A) {c : Chain X n} (hc : c ∈ A.space n) (k : ℕ) :
    repeated X n k c ∈ A.space n := by
  induction k with
  | zero => rwa [repeated_zero]
  | succ k ih => rw [repeated_succ]; exact a ih (Stokes.mesh_at _)

theorem Stable.distance (a : Stable A) {c : Chain X n} (hc : c ∈ A.space n) (hz : fullBoundary X n c = 0)
    (k : ℕ) : ∃ b ∈ A.space (n+1), c = repeated X n k c + boundary X n b := by
  cases n with
  | zero => exact ⟨0,Submodule.zero_mem _,by rw [repeated_point,map_zero,add_zero]⟩
  | succ n =>
    induction k with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [repeated_zero,map_zero,add_zero]⟩
    | succ k ih =>
      obtain ⟨b,hb,he⟩ := ih
      let d := repeated X (n+1) k c
      have hd : boundary X n d = 0 := by
        rw [show d = _ from rfl,boundary_repeated,show boundary X n c = 0 from hz,map_zero]
      have ht : bridge X (n+1) d ∈ A.space (n+2) := a (a.repeat hc k) (Stokes.connecting_at _)
      refine ⟨bridge X (n+1) d + b, Submodule.add_mem _ ht hb,?_⟩
      rw [repeated_succ,map_add,bridge_boundary,hd,map_zero,sub_zero,← add_assoc]
      exact he.trans (congrArg (· + boundary X (n+1) b) (add_sub_cancel _ _).symm)

theorem subdivision (a : Stable A) (b : Stable B)
    (ha : ∀ n c, c ∈ B.space n → ∃ k, repeated X n k c ∈ A.space n) : Same A B := by
  constructor
  · intro n c hc hz
    obtain ⟨k,hk⟩ := ha n c hc
    exact ⟨_,hk,b.distance hc hz k⟩
  · intro n c hc t ht he
    have hz : fullBoundary X n c = 0 := by rw [he,fullBoundary_boundary]
    obtain ⟨k,hk⟩ := ha _ t ht
    obtain ⟨u,hu,hh⟩ := a.distance hc hz k
    refine ⟨_,Submodule.add_mem _ hk hu,?_⟩
    rw [map_add,boundary_repeated,← he]
    exact hh

end hStable

/-!
## Two open sets and the Mayer–Vietoris cone
-/

section hMayer

variable {X : Type} [TopologicalSpace X] {m n : ℕ} (f : C(X,RealSpace m))
  {I S T U : Set X}

theorem small_union (hs : IsOpen (incl U ⁻¹' S)) (ht : IsOpen (incl U ⁻¹' T)) (hc : U ⊆ S ∪ T)
    {c : Chain X n} (hu : c ∈ (ordinary U).space n) :
    ∃ k, repeated X n k c ∈ supports (within S n ∪ within T n) := by
  classical
  obtain ⟨b,rfl⟩ := lift_supported U hu
  let A := incl U ⁻¹' S
  let B := incl U ⁻¹' T
  let R := (A ×ˢ A) ∪ (B ×ˢ B)
  have hR : IsOpen R := (hs.prod hs).union (ht.prod ht)
  have hd (x : U) : (x,x) ∈ R := (hc x.prop).imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩)
  obtain ⟨k,hk⟩ := (small_chain hR hd b).exists
  refine ⟨k,?_⟩
  rw [repeated_natural]
  refine supports_push ?_ hk
  intro σ h
  by_cases hσ : ∀ x, σ x ∈ A
  · exact .inl hσ
  obtain ⟨x,hx⟩ := not_forall.mp hσ
  exact .inr fun y => ((h x y).resolve_left (fun hh => hx hh.1)).2

theorem open_cover (hs : IsOpen (incl U ⁻¹' S)) (ht : IsOpen (incl U ⁻¹' T)) (hc : U ⊆ S ∪ T) :
    Same (join (active f S) (active f T)) (active f U) := by
  refine subdivision (Stable.join' (stable_active f S) (stable_active f T)) (stable_active f U) ?_
  intro n c hu
  obtain ⟨k,hk⟩ := small_union hs ht hc (c := c) (fun _ h => (hu h).1)
  have hv := Stable.repeat (stable_active f U) hu k
  exact ⟨k,fun _ h => (hk h).imp (fun h' => ⟨h',(hv h).2⟩) (fun h' => ⟨h',(hv h).2⟩)⟩

variable (i : I ⊆ S) (j : I ⊆ T) (p : S ⊆ U) (q : T ⊆ U)

def mayer : Map (active f U).total ((cut f i).difference (cut f j)).cone :=
  ((cut f i).difference (cut f j)).include' ((cut f p).pair (cut f q))
    (match_at (active_le f I i) (active_le f I j) (active_le f S p) (active_le f T q))

theorem mayer_bijective (hi : S ∩ T ⊆ I) (hc : U ⊆ S ∪ T)
    (hs : IsOpen (incl U ⁻¹' S)) (ht : IsOpen (incl U ⁻¹' T)) :
    Bijective (mayer f i j p q).h := by
  refine cover_bijective (active_le f I i) (active_le f I j) (active_le f S p) (active_le f T q)
    ?_ (open_cover f hs ht hc)
  exact fun _ _ h => ⟨fun x => hi ⟨h.1.1 x,h.2.1 x⟩,h.1.2⟩

theorem union_bijective (hs : IsOpen S) (ht : IsOpen T) :
    Bijective (mayer f (S := S) (T := T) inter_subset_left inter_subset_right
      subset_union_left subset_union_right).h :=
  mayer_bijective f _ _ _ _ Subset.rfl Subset.rfl
    (hs.preimage (incl _).continuous) (ht.preimage (incl _).continuous)

end hMayer

end
end SharpPeriods.Cochains
