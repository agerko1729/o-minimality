module

public import PeriodCoherent.Restrictions
public import PeriodCoherent.Presentation

@[expose] public section

/-!
# Exactness of the fixed-degree augmented Čech presentation
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Coherent

open scoped BigOperators

open Finset Koszul MvPolynomial

variable {ι A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [Module (Poly ι A) M] [IsScalarTower A (Poly ι A) M]

abbrev High (n : ℕ) (x : Cochains M (vars ι A)) := ∀ S : Finset ι, S.card < n → x S = 0

omit [Module A M] [IsScalarTower A (Poly ι A) M] in
theorem high_next [LinearOrder ι] {n : ℕ} {x : Cochains M (vars ι A)} (h : High n x) :
    High (n+1) (boundary M (vars ι A) x) := by
  intro S hs
  refine sum_eq_zero fun i hi => ?_
  have ht := card_erase_add_one hi
  rw [h _ (by omega),map_zero,zsmul_zero]

namespace Pieces
variable (W : Pieces ι A M) {j : ℕ} (d : Fin j → ℤ) (f : Free ι A j →ₗ[Poly ι A] M)
  (h : ∀ b, ((twist ι A d).piece b).map (f.restrictScalars A) = W.piece b) (c : ℤ)

include h in
theorem sec_map {x : Cochains (Free ι A j) (vars ι A)} (hx : x ∈ (twist ι A d).sections c) :
    push (vars ι A) f x ∈ W.sections c := by
  refine (W.mem_sec c _).mpr fun S => ?_
  rw [← W.local_map d f h c S]
  exact ⟨x S,hx _ (Set.mem_univ _),rfl⟩

include h in
theorem lift_high {x : Cochains M (vars ι A)} {n : ℕ} (hx : x ∈ W.sections c) (hn : High n x) :
    ∃ y ∈ (twist ι A d).sections c, High n y ∧ push (vars ι A) f y = x := by
  have hf (S : Finset ι) : ∃ y ∈ (twist ι A d).localPiece c S,
      (S.card < n → y = 0) ∧ Away.send (mon A S) f y = x S := by
    by_cases ht : S.card < n
    · exact ⟨0,Submodule.zero_mem _,fun _ => rfl,(map_zero _).trans (hn S ht).symm⟩
    have hv := (W.mem_sec c x).mp hx S
    rw [← W.local_map d f h c S] at hv
    obtain ⟨y,hy,he⟩ := hv
    exact ⟨y,hy,fun hb => (ht hb).elim,he⟩
  choose y hy hn he using hf
  exact ⟨y,fun S _ => hy S,hn,funext he⟩

theorem sec_relations (x : Cochains (Free ι A j) (vars ι A)) :
    x ∈ (relations d f).sections c ↔ x ∈ (twist ι A d).sections c ∧ push (vars ι A) f x = 0 := by
  rw [mem_sec,mem_sec]
  simp only [local_relations,Submodule.mem_inf,LinearMap.mem_ker,forall_and]
  exact and_congr_right fun _ => ⟨fun h => funext h,fun h S => congrFun h S⟩

end Pieces

end SharpPeriods.Coherent
