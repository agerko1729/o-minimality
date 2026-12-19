module

public import PeriodFiltered.Columns

@[expose] public section

/-!
# Ordering arbitrary finite incidence labels
-/

namespace SharpPeriods.Filtered

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Signs on a product of incidence diagrams
-/

section Product

open Cartan
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J] (A : Index ι) (B : Index J)

abbrev Product (ι J : Type) := Σ _ : ι, J

def sign (b : J) := (-1:ℤ)^(B.degree b).val

def vertical (x y : Product ι J) : ℤ := if x.1 = y.1 then B.sign x.2 y.2 else 0

def horizontal (x y : Product ι J) : ℤ := if x.2 = y.2 then sign B x.2 * A.sign x.1 y.1 else 0

def coefficient (x y : Product ι J) := vertical B x y + horizontal A B x y

variable (x y : Product ι J)

theorem vertical_sum (f : Product ι J → ℤ) :
    ∑ z, vertical B x z * f z = ∑ b, B.sign x.2 b * f ⟨x.1,b⟩ := by
  rw [Fintype.sum_sigma,Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [vertical]

theorem horizontal_sum (f : Product ι J → ℤ) :
    ∑ z, horizontal A B x z * f z = ∑ a, sign B x.2 * A.sign x.1 a * f ⟨a,x.2⟩ := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [horizontal]

theorem vertical_square : ∑ z, vertical B x z * vertical B z y = 0 := by
  rw [vertical_sum]
  by_cases h : x.1 = y.1
  · simpa only [vertical,ite_eq_left h] using B.square x.2 y.2
  · simp only [vertical,ite_eq_right h,mul_zero,Finset.sum_const_zero]

theorem horizontal_square : ∑ z, horizontal A B x z * horizontal A B z y = 0 := by
  rw [horizontal_sum]
  by_cases h : x.2 = y.2
  · simp only [horizontal,ite_eq_left h]
    simp_rw [mul_mul_mul_comm (sign B x.2) _ (sign B x.2)]
    rw [← Finset.mul_sum,A.square,mul_zero]
  · simp only [horizontal,ite_eq_right h,mul_zero,Finset.sum_const_zero]

theorem cancel : (∑ z, vertical B x z * horizontal A B z y) + (∑ z, horizontal A B x z * vertical B z y) = 0 := by
  rw [vertical_sum,horizontal_sum]
  simp only [vertical,horizontal,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : B.sign x.2 y.2 = 0
  · simp [h]
  have he : sign B x.2 = -sign B y.2 := by
    rw [sign,← (B.lower _ _ h).2,pow_succ,mul_neg_one]; rfl
  rw [he]; ring

theorem square : ∑ z, coefficient A B x z * coefficient A B z y = 0 := by
  simp only [coefficient,add_mul,mul_add,Finset.sum_add_distrib,vertical_square,horizontal_square,zero_add,add_zero]
  exact (add_comm ..).trans (cancel A B x y)

end Product

/-!
## Total incidence and its vertical columns
-/

section Square

open Cartan
open scoped Classical

variable {ι J : Type} [Fintype ι] [Fintype J] (A : Index ι) (B : Index J)

def Reflexive := ∀ i, A.below i i

theorem no_loop (i : ι) : A.sign i i = 0 := by
  by_contra h
  have he := (A.lower _ _ h).2
  omega

def product (r : Reflexive A) (t : Reflexive B) : Index (Product ι J) where
  levels := A.levels+B.levels
  degree x := ⟨(A.degree x.1).val+(B.degree x.2).val,Nat.add_lt_add (A.degree _).isLt (B.degree _).isLt⟩
  below x y := A.below x.1 y.1 ∧ B.below x.2 y.2
  trans _ _ _ h g := ⟨A.trans _ _ _ h.1 g.1,B.trans _ _ _ h.2 g.2⟩
  sign := coefficient A B
  lower y x h := by
    change _ ∧ (A.degree x.1).val+(B.degree x.2).val+1 = (A.degree y.1).val+(B.degree y.2).val
    by_cases h₁ : y.1 = x.1
    · simp only [coefficient,vertical,horizontal,h₁,ite_true,no_loop,mul_zero,ite_self,add_zero] at h
      obtain ⟨hb,hd⟩ := B.lower _ _ h
      exact ⟨⟨h₁.symm ▸ r _,hb⟩,by rw [h₁,← hd]; omega⟩
    by_cases h₂ : y.2 = x.2
    · simp only [coefficient,vertical,horizontal,ite_eq_right h₁,ite_eq_left h₂,zero_add] at h
      obtain ⟨ha,hd⟩ := A.lower _ _ (right_ne_zero_of_mul h)
      exact ⟨⟨ha,h₂.symm ▸ t _⟩,by rw [h₂,← hd]; omega⟩
    · simp [coefficient,vertical,horizontal,h₁,h₂] at h
  square := square A B

variable {s : ℕ} (U : Index (Fin s))

def Later := ∀ i j, U.sign i j ≠ 0 → j ≤ i

theorem ordered (r : Reflexive U) (t : Reflexive B) (h : Later U) :
    Ordered (product U B r t) (fun _ => B) where
  within i _ _ g := ⟨r i,g⟩
  same i b c := by
    change coefficient U B ⟨i,b⟩ ⟨i,c⟩ = _
    simp [coefficient,vertical,horizontal,no_loop]
  later j k g := by
    by_cases he : j.1 = k.1
    · exact he.ge
    apply h
    intro hz
    apply g
    change coefficient U B j k = 0
    simp [coefficient,vertical,horizontal,he,hz]

end Square

/-!
## The incidence diagram of a pair
-/

section Pair

open Cartan

def edge (i j : Fin 2) : ℤ := if i=1 ∧ j=0 then 1 else 0

def arrow : Index (Fin 2) where
  levels := 2
  degree := id
  below := (· ≤ ·)
  trans _ _ _ := le_trans
  sign := edge
  lower j i h := by
    by_cases e : j=1 ∧ i=0
    · obtain ⟨rfl,rfl⟩ := e; decide
    · simp [edge,e] at h
  square k i := by
    rw [Fin.sum_univ_two]
    simp [edge]

theorem arrow_refl : Reflexive arrow := fun _ => le_rfl

theorem arrow_later : Later arrow := fun i j h => (arrow.lower i j h).1

variable {ι : Type} [LinearOrder ι] [Fintype ι]

theorem cech_refl : Reflexive (Koszul.index ι) := fun _ => le_rfl

def relative (ι : Type) [LinearOrder ι] [Fintype ι] :=
  product arrow (Koszul.index ι) arrow_refl cech_refl

theorem relative_ordered : Ordered (relative ι) (fun _ => Koszul.index ι) :=
  ordered _ _ arrow_refl cech_refl arrow_later

theorem relative_sign (a b : Koszul.Face ι) :
    (relative ι).sign ⟨1,a⟩ ⟨0,b⟩ = if a=b then sign (Koszul.index ι) a else 0 := by
  classical
  simp [relative,product,coefficient,vertical,horizontal,arrow,edge]

end Pair

/-!
## Ordering arbitrary finite incidence labels
-/

section Reindex

open Cartan

variable {J : Type} [Fintype J] (B : Index J) {s : ℕ} (e : Fin s ≃ J)

def reindex : Index (Fin s) where
  levels := B.levels
  degree := B.degree ∘ e
  below i j := B.below (e i) (e j)
  trans i j k := B.trans (e i) (e j) (e k)
  sign j i := B.sign (e j) (e i)
  lower j i := B.lower (e j) (e i)
  square k i := (e.sum_comp (fun j => B.sign (e k) j * B.sign j (e i))).trans (B.square _ _)

theorem reindex_refl (h : Reflexive B) : Reflexive (reindex B e) := fun _ => h _

theorem sorted : ∃ g : Fin (Fintype.card J) ≃ J, Later (reindex B g) := by
  let f := fun i => toLex (B.degree i,Fintype.equivFin J i)
  have hf : Function.Injective f := fun _ _ h => (Fintype.equivFin J).injective (congrArg Prod.snd (toLex.injective h))
  let : LinearOrder J := LinearOrder.lift' f hf
  let g := Fintype.orderIsoFinOfCardEq J rfl
  refine ⟨g.toEquiv,fun i j he => g.le_iff_le.mp ?_⟩
  change f (g j) ≤ f (g i)
  apply Prod.Lex.le_iff.mpr
  left
  change (B.degree (g j)).val < (B.degree (g i)).val
  exact (Nat.lt_succ_self _).trans_eq (B.lower (g i) (g j) he).2

end Reindex

end
end SharpPeriods.Filtered
