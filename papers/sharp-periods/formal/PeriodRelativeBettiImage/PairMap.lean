module

public import PeriodRelativeBettiImage.Quasi

@[expose] public section

/-!
# The cone criterion for a cochain comparison in nonnegative degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace PairMap

variable {K L : CochainComplex Mod ℕ} (f : K ⟶ L)

/-- The shifted cone in degrees zero and above. -/
abbrev terms (_f : K ⟶ L) : ℕ → Mod
  | 0 => K.X 0
  | n+1 => ModuleCat.of ℂ (K.X (n+1) × L.X n)

def delta : (n : ℕ) → terms f n →ₗ[ℂ] terms f (n+1)
  | 0 => (K.d 0 1).hom.prod (f.f 0).hom
  | n+1 =>
    let a := LinearMap.fst ℂ (K.X (n+1)) (L.X n)
    let b := LinearMap.snd ℂ (K.X (n+1)) (L.X n)
    ((K.d (n+1) (n+2)).hom.comp a).prod
      ((f.f (n+1)).hom.comp a - (L.d n (n+1)).hom.comp b)

theorem square (n : ℕ) (a : terms f n) : delta f (n+1) (delta f n a) = 0 := by
  cases n with
  | zero =>
    change (K.d 1 2 (K.d 0 1 a), f.f 1 (K.d 0 1 a) - L.d 0 1 (f.f 0 a)) = (0,0)
    rw [twice,commute,sub_self]
  | succ n =>
    rcases a with ⟨u,v⟩
    change (K.d (n+2) (n+3) (K.d (n+1) (n+2) u),
      f.f (n+2) (K.d (n+1) (n+2) u) - L.d (n+1) (n+2) (f.f (n+1) u - L.d n (n+1) v)) = (0,0)
    rw [twice,map_sub,commute,twice,sub_zero,sub_self]

def Acyclic : Prop :=
  ∀ (n : ℕ) (x : terms f (n+1)), delta f (n+1) x = 0 → ∃ y, delta f n y = x

theorem closes (n : ℕ) (a : K.X (n+1)) (b : L.X n) :
    delta f (n+1) (a,b) = 0 ↔ K.d (n+1) (n+2) a = 0 ∧ f.f (n+1) a = L.d n (n+1) b := by
  change (_,f.f (n+1) a - L.d n (n+1) b) = (0,0) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero]
  rfl

def insert : (n : ℕ) → K.X n → terms f n
  | 0,a => a
  | _+1,a => (a,0)

theorem delta_insert (n : ℕ) (a : K.X n) : delta f n (insert f n a) = (K.d n (n+1) a,f.f n a) := by
  cases n with
  | zero => rfl
  | succ n =>
    change (_,f.f (n+1) a - L.d n (n+1) 0) = (_,f.f (n+1) a)
    rw [map_zero,sub_zero]
    rfl

theorem exact_of_onto (hs : ∀ n, Function.Surjective (f.f n))
    (he : ∀ (n : ℕ) x, f.f (n+1) x = 0 → K.d (n+1) (n+2) x = 0 →
      ∃ y, f.f n y = 0 ∧ K.d n (n+1) y = x) : Acyclic f := by
  rintro n ⟨a,b⟩ h
  obtain ⟨ha,hb⟩ := (closes f n a b).mp h
  obtain ⟨v,hv⟩ := hs n b
  obtain ⟨y,hy,eq⟩ := he n (a - K.d n (n+1) v) (by rw [map_sub,← commute,hv,hb,sub_self])
    (by rw [map_sub,ha,twice,sub_self])
  refine ⟨insert f n (y+v),?_⟩
  rw [delta_insert,map_add,map_add,hy,eq,hv,sub_add_cancel,zero_add]

end PairMap

end SharpPeriods.RelativeBetti.Image
