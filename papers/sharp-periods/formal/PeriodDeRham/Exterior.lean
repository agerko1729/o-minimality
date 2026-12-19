module

public import PeriodDeRham.Pullback
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic

@[expose] public section

/-!
# Action of Kähler differentials

Inserting a leading differential defines a derivation
into the module of linear operators on words. Its
factorization through Kähler differentials gives the
action of every one-form.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (n : ℕ)

abbrev One := KaehlerDifferential K A

abbrev op := Omega K A n →ₗ[A] Omega K A (n+1)

theorem wedge_base (a : K) : wedge K (algebraMap K A a) n = 0 :=
  DeRham.ext K (fun v => (wedge_apply K _ v).trans (symbol_base K _ 0 a (by simp)))

theorem wedge_add (a b : A) : wedge K (a+b) n = wedge K a n + wedge K b n := by
  refine DeRham.ext K fun v => ?_
  rw [LinearMap.add_apply,wedge_apply,wedge_apply,wedge_apply,cons_sum]

theorem wedge_mul (a b : A) : wedge K (a*b) n = a • wedge K b n + b • wedge K a n := by
  refine DeRham.ext K fun v => ?_
  rw [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,wedge_apply,wedge_apply,wedge_apply,cons_mul]

def insertion : Derivation K A (op K A n) :=
  Derivation.mk'
    { toFun := fun a => wedge K a n
      map_add' := wedge_add K A n
      map_smul' := fun a b => by
        rw [Algebra.smul_def,wedge_mul,wedge_base,smul_zero,add_zero,IsScalarTower.algebraMap_smul]
        rfl }
    (wedge_mul K A n)

def act : One K A →ₗ[A] op K A n := (insertion K A n).liftKaehlerDifferential

theorem act_d (a : A) : act K A n (KaehlerDifferential.D K A a) = wedge K a n :=
  (insertion K A n).liftKaehlerDifferential_comp_D a

variable {K A n}

theorem one_induction {P : One K A → Prop} (hd : ∀ a, P (KaehlerDifferential.D K A a)) (hz : P 0)
    (ha : ∀ x y, P x → P y → P (x+y)) (hm : ∀ (c : A) x, P x → P (c • x)) (x : One K A) : P x := by
  have hx : x ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨a,rfl⟩ := hx; exact hd a
  | zero => exact hz
  | add x y _ _ ix iy => exact ha x y ix iy
  | smul c x _ ix => exact hm c x ix

theorem basic_square (a : A) (x : Omega K A n) : wedge K a (n+1) (wedge K a n x) = 0 := by
  have he : (wedge K a (n+1)).comp (wedge K a n) = 0 := by
    refine DeRham.ext K fun v => ?_
    rw [LinearMap.comp_apply,wedge_apply,wedge_apply,LinearMap.zero_apply]
    exact symbol_equal K _ (i := (0 : Fin (n+1)).succ) (j := 0) (by simp) (Fin.succ_ne_zero _)
  exact LinearMap.congr_fun he x

theorem basic_pair (a b : A) (x : Omega K A n) :
    wedge K a (n+1) (wedge K b n x) + wedge K b (n+1) (wedge K a n x) = 0 := by
  have he := basic_square (a+b) x
  simp only [wedge_add,LinearMap.add_apply,map_add,basic_square,add_zero,zero_add] at he
  exact (add_comm _ _).trans he

end SharpPeriods.DeRham

end

/-!
## Anticommutation on arbitrary one-forms
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] {n : ℕ}

def both (u v : One K A) (x : Omega K A n) :=
  act K A (n+1) u (act K A n v x) + act K A (n+1) v (act K A n u x)

theorem extend_pair (v : One K A) (x : Omega K A n)
    (h : ∀ a, both (KaehlerDifferential.D K A a) v x = 0) (u : One K A) : both u v x = 0 := by
  refine one_induction (P := fun t => both t v x = 0) h ?_ ?_ ?_ u
  · simp [both]
  · intro a b ha hb
    unfold both at *
    rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,map_add,add_add_add_comm,ha,hb,add_zero]
  · intro c a ha
    unfold both at *
    rw [map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,← smul_add,ha,smul_zero]

theorem pair (u v : One K A) (x : Omega K A n) : both u v x = 0 := by
  refine extend_pair v x (fun a => ?_) u
  rw [show both _ _ x = both v (KaehlerDifferential.D K A a) x from add_comm ..]
  refine extend_pair _ x (fun b => ?_) v
  simp only [both,act_d,basic_pair]

theorem square (u : One K A) (x : Omega K A n) :
    act K A (n+1) u (act K A n u x) = 0 := by
  refine one_induction (P := fun t => act K A (n+1) t (act K A n t x) = 0) ?_ ?_ ?_ ?_ u
  · intro a
    rw [act_d,act_d,basic_square]
  · simp
  · intro a b ha hb
    simp only [map_add,LinearMap.add_apply,ha,hb,add_zero,zero_add]
    exact pair b a x
  · intro c a ha
    simp only [map_smul,LinearMap.smul_apply,ha,smul_zero]

variable (K A)

def stack : (n : ℕ) → (Fin n → One K A) → Omega K A n
  | 0, _ => symbol K Fin.elim0
  | n+1, v => act K A n (v 0) (stack n (Fin.tail v))

variable {K A}

theorem stack_add (v : Fin n → One K A) (i : Fin n) (u w : One K A) :
    stack K A n (update v i (u+w)) = stack K A n (update v i u) + stack K A n (update v i w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [stack,update_self,Fin.tail_update_zero,map_add,LinearMap.add_apply]
    | succ i => simp only [stack,update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,ih,map_add]

theorem stack_smul (v : Fin n → One K A) (i : Fin n) (c : A) (u : One K A) :
    stack K A n (update v i (c • u)) = c • stack K A n (update v i u) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp only [stack,update_self,Fin.tail_update_zero,map_smul,LinearMap.smul_apply]
    | succ i => simp only [stack,update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ,ih,map_smul]

theorem stack_annul (v : Fin n → One K A) (i : Fin n) : act K A n (v i) (stack K A n v) = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [stack]
    cases i using Fin.cases with
    | zero => exact square ..
    | succ i =>
      have h := pair (v i.succ) (v 0) (stack K A n (Fin.tail v))
      have hi : act K A n (v i.succ) (stack K A n (Fin.tail v)) = 0 := ih (Fin.tail v) i
      rwa [both,hi,map_zero,add_zero] at h

theorem stack_equal (v : Fin n → One K A) (i j : Fin n) (he : v i = v j) (hi : i ≠ j) : stack K A n v = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [stack]
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j => rw [he]; exact stack_annul (Fin.tail v) j
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [← he]; exact stack_annul (Fin.tail v) i
      | succ j => rw [ih (Fin.tail v) i j he (by simpa using hi),map_zero]

end SharpPeriods.DeRham

end

/-!
## Identification with exterior powers of Kähler differentials

The symbol of a word maps to the corresponding wedge
of universal differentials. Iterated insertion gives
the inverse without a characteristic restriction.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A] (n : ℕ)

abbrev Exterior := ↥(⋀[A]^n (One K A))

def onWords (v : Word A n) : Exterior K A n := exteriorPower.ιMulti A n (KaehlerDifferential.D K A ∘ v)

theorem exterior_rule : Rule K (onWords K A n) := by
  let D := KaehlerDifferential.D K A
  let e := exteriorPower.ιMulti A n (M := One K A)
  have hu (v : Word A n) i a : D ∘ update v i a = update (D ∘ v) i (D a) := by
    funext j
    by_cases h : j = i <;> simp [h]
  change Rule K (fun v => e (D ∘ v))
  constructor
  · exact fun _ _ _ h he => e.map_eq_zero_of_eq _ (congrArg D h) he
  · exact fun _ i a h => e.map_coord_zero i ((congrArg D h).trans (D.map_algebraMap a))
  · intro v i a b
    simp only [hu,map_add,AlternatingMap.map_update_add]
  · intro v i a b
    simp only [hu,D.leibniz,AlternatingMap.map_update_add,AlternatingMap.map_update_smul]

def asWedge := (exterior_rule K A n).descend

theorem asWedge_symbol (v : Word A n) : asWedge K A n (symbol K v) = onWords K A n v :=
  (exterior_rule K A n).on_symbol v

def stacked : One K A [⋀^Fin n]→ₗ[A] Omega K A n where
  toFun := stack K A n
  map_update_add' := by
    intro t v i x y
    rw [Subsingleton.elim t (instDecidableEqFin n)]
    exact stack_add v i x y
  map_update_smul' := by
    intro t v i c x
    rw [Subsingleton.elim t (instDecidableEqFin n)]
    exact stack_smul v i c x
  map_eq_zero_of_eq' := stack_equal

def fromWedge : Exterior K A n →ₗ[A] Omega K A n :=
  exteriorPower.alternatingMapLinearEquiv (stacked K A n)

theorem stack_word (v : Word A n) : stack K A n (KaehlerDifferential.D K A ∘ v) = symbol K v := by
  induction n with
  | zero => exact congrArg (symbol K) (Subsingleton.elim _ _)
  | succ n ih =>
    change act K A n (KaehlerDifferential.D K A (v 0)) (stack K A n (KaehlerDifferential.D K A ∘ Fin.tail v)) = _
    rw [act_d,ih,wedge_apply,Fin.cons_self_tail]

theorem fromWedge_word (v : Word A n) : fromWedge K A n (onWords K A n v) = symbol K v := by
  unfold fromWedge onWords
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact stack_word K A n v

theorem word_span : Submodule.span A (Set.range (onWords K A n)) = ⊤ := by
  rw [← exteriorPower.ιMulti_span_of_span A n (One K A) (KaehlerDifferential.span_range_derivation K A)]
  congr 1
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,fun _ ⟨i,hi⟩ => ⟨v i,hi⟩,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    choose w hw using fun i => hv (Set.mem_range_self i)
    exact ⟨w,congrArg _ (funext hw)⟩

def exterior : Omega K A n ≃ₗ[A] Exterior K A n :=
  LinearEquiv.ofLinearMap (asWedge K A n) (fromWedge K A n)
    (LinearMap.ext_on (word_span K A n) (by
      rintro _ ⟨v,rfl⟩
      rw [LinearMap.comp_apply,fromWedge_word,asWedge_symbol,LinearMap.id_apply]))
    (DeRham.ext K (fun v => by
      rw [LinearMap.comp_apply,asWedge_symbol,fromWedge_word,LinearMap.id_apply]))

theorem exterior_symbol (v : Word A n) : exterior K A n (symbol K v) = onWords K A n v :=
  asWedge_symbol K A n v

end SharpPeriods.DeRham