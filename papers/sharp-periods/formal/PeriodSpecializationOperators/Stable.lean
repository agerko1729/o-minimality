module

public import PeriodSpecializationCenter.Theorem

@[expose] public section

/-!
# Uniform stabilization in all leading degrees
-/

namespace SharpPeriods.SpecializationOperators

open Function

set_option autoImplicit false

noncomputable section

/-!
## Finitely generated submodules stable under a family of operators
-/

section oBasics

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  (t : Set (Module.End R M)) (S : Submodule R M)

/-- Closure under the specified endomorphisms. -/
def Stable := ∀ f ∈ t, ∀ x ∈ S, f x ∈ S

/-- Generation under the endomorphisms. -/
def Generated := ∃ c : Finset M, (∀ x ∈ c, x ∈ S) ∧
  ∀ T : Submodule R M, Stable t T → (∀ x ∈ c, x ∈ T) → S ≤ T

def Noetherian := ∀ N : Submodule R M, N ≤ S → Stable t N → Generated t N

def hull (c : Finset M) := sInf {T : Submodule R M | Stable t T ∧ ∀ x ∈ c, x ∈ T}

theorem hull_le {c : Finset M} (h : Stable t S) (ht : ∀ x ∈ c, x ∈ S) :
    hull t c ≤ S := sInf_le ⟨h,ht⟩

theorem inside (c : Finset M) (x : M) (hx : x ∈ c) : x ∈ hull t c :=
  Submodule.mem_sInf.mpr fun _ h => h.2 x hx

theorem stable_hull (c : Finset M) : Stable t (hull t c) := by
  intro f hf x hx
  exact Submodule.mem_sInf.mpr fun _ h => h.1 _ hf _ (hull_le _ _ h.1 h.2 hx)

theorem generated_hull (c : Finset M) : Generated t (hull t c) := ⟨c,inside t c,fun T => hull_le t T (c := c)⟩

theorem fg (h : S.FG) : Generated t S := by
  obtain ⟨c,rfl⟩ := h
  exact ⟨c,fun _ h => Submodule.subset_span h,fun _ _ h => Submodule.span_le.mpr h⟩

theorem empty [IsNoetherianRing R] (h : Generated ∅ S) : Noetherian ∅ S := by
  obtain ⟨c,_,he⟩ := h
  have h' : S ≤ Submodule.span R (c : Set M) := he _ (by simp [Stable]) (fun _ h => Submodule.subset_span h)
  exact fun T ht _ => fg ∅ T ((Submodule.fg_span c.finite_toSet).of_le (ht.trans h'))

variable {t S}

theorem Stable.mono {s : Set (Module.End R M)} (h : Stable t S) (e : s ⊆ t) : Stable s S :=
  fun f hf => h f (e hf)

theorem Stable.sup {T : Submodule R M} (h : Stable t S) (k : Stable t T) : Stable t (S ⊔ T) := by
  intro f hf x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem_sup (h f hf y hy) (k f hf z hz)

theorem Stable.iSup {ι : Type} {T : ι → Submodule R M} (h : ∀ i, Stable t (T i)) : Stable t (⨆ i, T i) := by
  intro f hf
  change (⨆ i, T i) ≤ (⨆ i, T i).comap f
  exact iSup_le fun i _ hx => (le_iSup T i) (h i f hf _ hx)

end oBasics

/-!
## Ascending stable families stop
-/

section oStops

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {t : Set (Module.End R M)} {S : Submodule R M}

theorem Noetherian.stops (h : Noetherian t S) (F : ℕ → Submodule R M) (hm : Monotone F)
    (he : ∀ k, F k ≤ S) (hf : ∀ k, Stable t (F k)) : ∃ k, ∀ j, F j ≤ F k := by
  classical
  obtain ⟨c,hc,hg⟩ := h _ (iSup_le he) (Stable.iSup hf)
  have hu (x : c) : ∃ n, x.val ∈ F n :=
    (Submodule.mem_iSup_of_directed _ hm.directed_le).mp (hc x x.prop)
  choose n hn using hu
  let l := Finset.univ.sup n
  have hl : (⨆ i, F i) ≤ F l := hg _ (hf l) fun x hx =>
    hm (Finset.le_sup (Finset.mem_univ (⟨x,hx⟩ : c))) (hn ⟨x,hx⟩)
  exact ⟨l,fun j => (le_iSup _ j).trans hl⟩

theorem noetherian (h : ∀ F : ℕ → Submodule R M, Monotone F → (∀ k, F k ≤ S) →
    (∀ k, Stable t (F k)) → ∃ k, F (k+1) ≤ F k) : Noetherian t S := by
  classical
  intro N hN ha
  by_contra! hn
  let T := {c : Finset M // ∀ x ∈ c, x ∈ N}
  have hr (c : T) : hull t c.val < N :=
    lt_of_le_of_ne (hull_le t N ha c.prop) (fun he => hn (he ▸ generated_hull t c.val))
  choose v hv hn' using fun c : T => IsConcreteLE.exists_of_lt (hr c)
  let next : T → T := fun c => ⟨insert (v c) c.val,by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hh
    · exact hv c
    · exact c.prop x hh⟩
  let a : ℕ → T := fun k => next^[k] ⟨∅,by simp⟩
  let F := fun k => hull t (a k).val
  have hs (k : ℕ) : (a (k+1)).val = insert (v (a k)) (a k).val :=
    congrArg Subtype.val (iterate_succ_apply' next k _)
  have he (k : ℕ) : F k ≤ F (k+1) :=
    hull_le t _ (stable_hull _ _) fun x hx => inside _ _ x (by rw [hs]; exact Finset.mem_insert_of_mem hx)
  obtain ⟨k,hk⟩ := h F (monotone_nat_of_le_succ he) (fun k => (hr (a k)).le.trans hN)
    (fun _ => stable_hull _ _)
  exact hn' (a k) (hk (inside t _ _ (by rw [hs]; exact Finset.mem_insert_self _ _)))

end oStops

/-!
## Uniform stabilization in all leading degrees
-/

section oGrid

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {t : Set (Module.End R M)} {S : Submodule R M}

theorem Noetherian.grid (h : Noetherian t S) (F : ℕ → ℕ → Submodule R M)
    (ha : ∀ i, Monotone (F i)) (hb : ∀ j, Monotone (fun i => F i j))
    (he : ∀ i j, F i j ≤ S) (hf : ∀ i j, Stable t (F i j)) :
    ∃ l, ∀ i j, F i j ≤ F l j := by
  obtain ⟨d,hd⟩ := h.stops (fun i => F i i) (fun i j hij => (ha i hij).trans (hb j hij))
    (fun i => he i i) (fun i => hf i i)
  choose k hk using fun j => h.stops (fun i => F i j) (hb j) (fun i => he i j) (fun i => hf i j)
  let l := max d ((Finset.range d).sup k)
  refine ⟨l,fun i j => ?_⟩
  by_cases hj : d ≤ j
  · exact (ha i (le_max_right i j)).trans ((hb _ (le_max_left i j)).trans
      ((hd _).trans ((ha d hj).trans (hb j (le_max_left _ _)))))
  · exact (hk j i).trans (hb j ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_of_not_ge hj))).trans
      (le_max_right _ _)))

end oGrid

end
end SharpPeriods.SpecializationOperators
