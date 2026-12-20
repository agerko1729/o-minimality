module

public import PeriodHypercover.Truncated
public import Mathlib.Data.Fintype.Sort

@[expose] public section

/-!
# Epi-mono factorization of the maps of finite ordinals
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.Hypercover


variable {m n : ℕ}

structure Factor (f : Arrow m n) where
  j : ℕ
  a : Arrow m j
  b : Arrow j n
  onto : Surjective a
  one : Injective b
  eq' : b.comp a = f

namespace Factor

def make (f : Arrow m n) : Factor f := by
  let S := range (f : Fin m → Fin n)
  let t : Fin m →o S := ⟨fun i => ⟨f i,mem_range_self i⟩,f.monotone⟩
  have ht : Surjective t := by
    rintro ⟨y,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := Fintype.orderIsoFinOfCardEq S rfl
  let a : Arrow m (Fintype.card S) := ⟨e.symm ∘ t,e.symm.monotone.comp t.monotone⟩
  let b : Arrow (Fintype.card S) n := ⟨fun i => (e i).val,e.monotone⟩
  refine ⟨_,a,b,e.symm.surjective.comp ht,Subtype.val_injective.comp e.injective,?_⟩
  exact DFunLike.ext _ _ fun i => congrArg Subtype.val (e.apply_symm_apply (t i))

variable {f : Arrow m n} (F : Factor f)

theorem le : F.j ≤ m := by simpa using Fintype.card_le_of_surjective _ F.onto

theorem lt (h : ¬Surjective f) : F.j < n := by
  have k : ¬Surjective F.b := fun g => h (F.eq' ▸ (show Surjective (F.b.comp F.a) from g.comp F.onto))
  simpa using Fintype.card_lt_of_injective_not_surjective _ F.one k

/-- Any other factorization through an injection contains the image. -/
theorem through {i : ℕ} (a : Arrow m i) (b : Arrow i n) (hb : Injective b) (e : b.comp a = f) :
    ∃ c : Arrow F.j i, b.comp c = F.b ∧ c.comp F.a = a := by
  choose s hs using F.onto
  have hm : Monotone s := by
    intro x y h
    rcases h.eq_or_lt with rfl|h
    · exact le_rfl
    by_contra! l
    have := F.a.monotone l.le
    rw [hs,hs] at this
    exact h.not_ge this
  let c := a.comp ⟨s,hm⟩
  have h : b.comp c = F.b := DFunLike.ext _ _ fun x =>
    (DFunLike.congr_fun (e.trans F.eq'.symm) (s x)).trans (congrArg F.b (hs x))
  exact ⟨c,h,DFunLike.ext _ _ fun x => hb ((DFunLike.congr_fun h (F.a x)).trans
    (DFunLike.congr_fun (F.eq'.trans e.symm) x))⟩

end Factor

end SharpPeriods.Hypercover
