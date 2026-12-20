module

public import PeriodSpecializationOperators.Stable

@[expose] public section

/-!
# Noetherianity under adjoining operators with scalar commutators
-/

namespace SharpPeriods.SpecializationOperators

open Function

set_option autoImplicit false

noncomputable section

/-!
## Successively adjoining one compatible operator
-/

section oFlag

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Compatible (x y : Module.End R M) : Prop := ∃ a : R, ∀ v, x (y v) - y (x v) = a • v

theorem Compatible.of_commute {x y : Module.End R M} (h : Commute x y) : Compatible x y :=
  ⟨0,fun v => by rw [zero_smul]; exact sub_eq_zero.mpr (DFunLike.congr_fun h.eq v)⟩

theorem Compatible.symm {x y : Module.End R M} (h : Compatible x y) : Compatible y x := by
  obtain ⟨a,ha⟩ := h
  exact ⟨-a,fun v => by rw [neg_smul,← ha,neg_sub]⟩

variable (X : Module.End R M) (B : Submodule R M)

def flag : ℕ → Submodule R M
  | 0 => ⊥
  | k+1 => B.map (X^k) ⊔ flag k

theorem mono : Monotone (flag X B) := monotone_nat_of_le_succ fun _ => le_sup_right

theorem power (k : ℕ) {v : M} (hv : v ∈ B) : (X^k) v ∈ flag X B (k+1) :=
  Submodule.mem_sup_left ⟨v,hv,rfl⟩

theorem step (k : ℕ) : Set.MapsTo X (flag X B k) (flag X B (k+1)) := by
  induction k with
  | zero =>
    intro x hx
    change x=0 at hx
    rw [hx,map_zero]
    exact (flag X B 1).zero_mem
  | succ k ih =>
    intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,← Module.End.mul_apply,← pow_succ']
    exact (flag X B _).add_mem (power X B _ hy) (Submodule.mem_sup_right (ih hz))

variable {X} {f : Module.End R M} (h : Compatible f X)
include h

theorem remainder (k : ℕ) {v : M} (hv : v ∈ B) : f ((X^k) v) - (X^k) (f v) ∈ flag X B k := by
  obtain ⟨a,ha⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    have he := (flag X B (k+1)).add_mem ((flag X B _).smul_mem a (power X B k hv)) (step X B k ih)
    rw [← ha,map_sub,sub_add_sub_cancel] at he
    rw [pow_succ']
    exact he

theorem preserve (hf : Set.MapsTo f B B) (k : ℕ) : Set.MapsTo f (flag X B k) (flag X B k) := by
  induction k with
  | zero => intro x hx; change x=0 at hx; simp [hx,flag]
  | succ k ih =>
    intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    have he := (flag X B (k+1)).add_mem (Submodule.mem_sup_right (remainder B h k hy)) (power X B k (hf hy))
    rw [sub_add_cancel] at he
    rw [map_add]
    exact (flag X B _).add_mem he (Submodule.mem_sup_right (ih hz))

end oFlag

/-!
## Leading coefficients of stable submodules
-/

section oLead

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {X : Module.End R M} {t : Set (Module.End R M)} {B : Submodule R M}
  (h : ∀ f ∈ t, Compatible f X) (hf : Stable t B)
include h hf

theorem flags (k : ℕ) : Stable t (flag X B k) := fun f he _ hx => preserve B (h f he) (hf f he) k hx

theorem entire : Stable (insert X t) (⨆ k, flag X B k) := by
  rintro f (rfl|he)
  · change (⨆ k, flag f B k) ≤ (⨆ k, flag f B k).comap f
    exact iSup_le fun j _ hx => (le_iSup (flag f B) (j+1)) (step f B j hx)
  · exact (Stable.iSup (flags h hf)) _ he

def lead (X : Module.End R M) (B S : Submodule R M) (k : ℕ) := B ⊓ (S ⊔ flag X B k).comap (X^k)

variable {S T : Submodule R M} (hs : Stable (insert X t) S)
include hs

theorem leading (k : ℕ) : Stable t (lead X B S k) := by
  rintro f he x ⟨hx,hp⟩
  have h₁ := (hs.mono (Set.subset_insert X t)).sup (flags h hf k) f he _ hp
  have h₂ := remainder B (h f he) k hx
  refine ⟨hf f he x hx,?_⟩
  have ht := (S ⊔ flag X B k).sub_mem h₁ (Submodule.mem_sup_right h₂)
  rwa [sub_sub_cancel] at ht

omit h hf in
theorem increasing : Monotone (lead X B S) := by
  apply monotone_nat_of_le_succ
  rintro k x ⟨hx,hp⟩
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hp
  refine ⟨hx,?_⟩
  change (X^(k+1)) x ∈ S ⊔ flag X B (k+1)
  rw [pow_succ',Module.End.mul_apply,← he,map_add]
  exact Submodule.add_mem_sup (hs _ (Set.mem_insert _ _) _ hu) (step X B k hv)

omit h hf hs in
theorem compare (h : T ≤ S) (he : ∀ k, lead X B S k ≤ lead X B T k) :
    ∀ k, S ⊓ flag X B k ≤ T := by
  intro k
  induction k with
  | zero => rw [flag,inf_bot_eq]; exact bot_le
  | succ k ih =>
    rintro x ⟨hx,hf⟩
    obtain ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hf
    have hc : (X^k) y ∈ S ⊔ flag X B k := Submodule.mem_sup.mpr
      ⟨_,hx,-z,(flag X B k).neg_mem hz,by simp⟩
    obtain ⟨w,hw,t,ht,he'⟩ := Submodule.mem_sup.mp (he k ⟨hy,hc⟩).2
    rw [← he',add_assoc] at hx ⊢
    have hz' : t+z ∈ S := by
      simpa only [add_sub_cancel_left] using S.sub_mem hx (h hw)
    exact T.add_mem hw (ih ⟨hz',(flag X B k).add_mem ht hz⟩)

end oLead

/-!
## Noetherianity under adjoining operators with scalar commutators
-/

section oHilbert

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {X : Module.End R M}
  {t : Set (Module.End R M)} {B : Submodule R M}

theorem adjoin (h : ∀ f ∈ t, Compatible f X) (hf : Stable t B) (he : Noetherian t B) :
    Noetherian (insert X t) (⨆ k, flag X B k) := by
  apply noetherian
  intro S hm hs ht
  obtain ⟨l,hl⟩ := he.grid (fun i j => lead X B (S i) j) (fun i => increasing (ht i))
    (fun _ _ _ h => inf_le_inf_left _ (Submodule.comap_mono (sup_le_sup_right (hm h) _)))
    (fun _ _ => inf_le_left) (fun i j => leading h hf (ht i) j)
  refine ⟨l,fun x hx => ?_⟩
  obtain ⟨k,hk⟩ := (Submodule.mem_iSup_of_directed _ (mono X B).directed_le).mp (hs (l+1) hx)
  exact compare (hm (Nat.le_succ l)) (hl (l+1)) k ⟨hx,hk⟩

theorem finite [IsNoetherianRing R] (ht : t.Finite) (h : ∀ f ∈ t, ∀ g ∈ t, Compatible f g)
    (hg : Generated t B) : Noetherian t B := by
  induction t,ht using Set.Finite.induction_on generalizing B with
  | empty => exact empty B hg
  | @insert f t _ _ ih =>
    have hs := Set.subset_insert f t
    obtain ⟨c,_,hc⟩ := hg
    let S := hull t c
    have hS : Noetherian t S := ih (fun x hx y hy => h _ (hs hx) _ (hs hy)) (generated_hull t c)
    have hf : ∀ x ∈ t, Compatible x f := fun x hx => h _ (hs hx) _ (Set.mem_insert _ _)
    have he : B ≤ ⨆ k, flag f S k :=
      hc _ (entire hf (stable_hull t c)) (fun x hx => (le_iSup (flag f S) 1) (power f S 0 (inside t c x hx)))
    exact fun U hu ha => adjoin hf (stable_hull t c) hS U (hu.trans he) ha

end oHilbert

end
end SharpPeriods.SpecializationOperators
