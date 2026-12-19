module

public import PeriodCoherent.Inclusion
public import PeriodCoherent.Bounds

@[expose] public section

/-!
# The augmentation contributes at most one finite degree piece
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

namespace Pieces

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M] [LinearOrder ι]
  (W : Pieces ι A M) (c : ℤ)

def slot : M →ₗ[A] Cochains M (vars ι A) :=
  (LinearMap.single A (fun S => Away.Loc (mon A S) M) ∅).comp
    ((Away.unit M (mon A (∅ : Finset ι))).restrictScalars A)

theorem augment {x : Cochains M (vars ι A)} (hx : x ∈ W.sections c) :
    x - W.embed c (W.drop c x hx) ∈ (W.piece c).map slot := by
  obtain ⟨k,y,hy,he⟩ := (W.mem_local c ∅).mp (hx _ (Set.mem_univ _))
  simp only [weightAt,card_empty,Nat.cast_zero,mul_zero,add_zero] at hy
  refine ⟨y,hy,funext fun S => ?_⟩
  change Pi.single (M := fun T => Away.Loc (mon A T) M) ∅ (Away.unit M _ y) S =
    x S - W.embed c (W.drop c x hx) S
  by_cases h : S = ∅
  · subst S
    rw [Pi.single_eq_same,embed_zero,sub_zero,← Away.clear _ k,he,
      show mon A (∅ : Finset ι)^k = 1 by simp [mon,prodAt],one_smul]
  · rw [Pi.single_eq_of_ne h,show W.embed c (W.drop c x hx) S = x S
      from W.embed_at c _ ⟨S,h⟩,sub_self]

variable [Fintype ι] [IsNoetherianRing A]

theorem open_bound (hg : W.Generated) (h : W.bounded c 0) :
    ∃ L : Submodule A (W.OpenRow c), L.FG ∧ ∀ x, W.cech c x = 0 → ∃ y, x - W.cech c y ∈ L := by
  obtain ⟨L,hL,hw⟩ := h
  let B := (boundary M (vars ι A)).restrictScalars A
  let Q := L ⊔ ((W.piece c).map slot).map B
  have hQ : Q.FG := hL.sup (((Generated.fg W c hg).map _).map _)
  refine ⟨Q.comap (W.embed c),Submodule.fg_of_fg_map_injective _ (W.embed_inj c)
    (hQ.of_le (Submodule.map_comap_le _ _)),fun x hx => ?_⟩
  have hz : boundary M (vars ι A) (W.embed c x) = 0 := by rw [← embed_boundary,hx,map_zero]
  obtain ⟨y,hy,he⟩ := hw _ (W.embed_mem c x) (fun _ hn => by omega) hz
  refine ⟨W.drop c y hy,?_⟩
  change W.embed c (x - W.cech c (W.drop c y hy)) ∈ Q
  rw [map_sub,embed_boundary]
  have hm : B (y - W.embed c (W.drop c y hy)) ∈ ((W.piece c).map slot).map B :=
    ⟨_,W.augment c hy,rfl⟩
  change W.embed c x - B (W.embed c (W.drop c y hy)) ∈ Q
  change W.embed c x - B y ∈ L at he
  rw [map_sub] at hm
  simpa only [sub_add_sub_cancel] using Submodule.add_mem_sup he hm

end Pieces

end SharpPeriods.Coherent
