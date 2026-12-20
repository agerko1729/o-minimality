module

public import PeriodCartan.Degrees

@[expose] public section

/-! # Restriction and relabeling of inhomogeneous alternating forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms.Alt

open Cartan
variable {I J R : Type} [CommRing R] (f : I → J)

abbrev Space (I R : Type) [CommRing R] := ↥(Cartan.forms I R)

def pull : Form J R →ₗ[R] Form I R where
  toFun w v := w (v.map f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ins_pull (w : Form J R) (i : I) : ins i (pull f w) = pull f (ins (f i) w) := rfl

theorem skew (w : Form J R) (h : Skew w) : Skew (pull f w) := by
  intro u v i j
  change w ((u ++ i::j::v).map f) = -w ((u ++ j::i::v).map f)
  rw [List.map_append,List.map_append,List.map_cons,List.map_cons,List.map_cons,List.map_cons,h]

def restrict : Space J R →ₗ[R] Space I R := (pull f).restrict (skew f)

def change (e : I ≃ J) : Space J R ≃ₗ[R] Space I R where
  toLinearMap := restrict e
  invFun := restrict e.symm
  left_inv w := by
    apply Subtype.ext
    funext v
    change w.val ((v.map e.symm).map e) = w.val v
    simp [comp_def]
  right_inv w := by
    apply Subtype.ext
    funext v
    change w.val ((v.map e).map e.symm) = w.val v
    simp [comp_def]

theorem differential (D : Frame J R) (a : Form J R) : pull f (exterior D a) = exterior (D ∘ f) (pull f a) := by
  funext v
  induction v generalizing a with
  | nil => rfl
  | cons j v ih =>
    change exterior D a (f j :: v.map f) = _
    rw [exterior_cons,exterior_cons,ins_pull,← ih]
    rfl

def insert (i : I) : Space I R →ₗ[R] Space I R := (ins i).restrict fun _ h => h.ins i

def split : Space (Option I) R →ₗ[R] Space I R × Space I R := (restrict some).prod ((restrict some).comp (insert none))

def empty : Space Empty R ≃ₗ[R] R where
  toFun w := w.val []
  invFun a := ⟨fun _ => a,fun _ _ i => Empty.elim i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := Subtype.ext <| funext fun v => by cases v with
    | nil => rfl
    | cons x _ => exact Empty.elim x
  right_inv _ := rfl

variable (h₂ : IsUnit (2:R))
include h₂ in
theorem split_injective : Injective (split (I := I) (R := R)) := by
  refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
  intro x hx
  have zero (v : List (Option I)) : ∀ w : Space (Option I) R, split w = 0 → w.val v = 0 := by
    induction v with
    | nil => exact fun _ h => congrArg (fun p : Space I R × Space I R => p.1.val []) h
    | cons i v ih =>
      intro w h
      have h₀ (u : List I) : w.val (u.map some) = 0 := congrArg (fun p : Space I R × Space I R => p.1.val u) h
      have h₁ (u : List I) : w.val (none :: u.map some) = 0 := congrArg (fun p : Space I R × Space I R => p.2.val u) h
      refine ih (insert i w) ?_
      apply Prod.ext <;> apply Subtype.ext <;> funext u
      · cases i with
        | none => exact h₁ u
        | some j => exact h₀ (j::u)
      change w.val (i::none::u.map some) = 0
      cases i with
      | none => exact Skew.repeated w.property h₂ _ _ (List.mem_cons_self ..)
      | some j => exact (w.property [] _ (some j) none).trans ((congrArg Neg.neg (h₁ (j::u))).trans neg_zero)
  exact Subtype.ext (funext fun v => zero v x hx)

end SharpPeriods.AlgebraicBundleForms.Alt


end

/-! ## Exterior decomposition along a coordinate -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleForms.Alt

open Cartan
variable {I R : Type} [CommRing R]

def join (a b : Form I R) : Form (Option I) R
  | [] => a []
  | none :: v => join b 0 v
  | some i :: v => join (ins i a) (-ins i b) v

theorem join_zero (v : List (Option I)) : join (0 : Form I R) 0 v = 0 := by
  induction v with
  | nil => rfl
  | cons i v ih => cases i <;> simpa [join] using ih

theorem join_neg (v : List (Option I)) (a b : Form I R) : join (-a) (-b) v = -join a b v := by
  induction v generalizing a b with
  | nil => rfl
  | cons i v ih =>
    cases i with
    | none => simpa only [join,neg_zero] using ih b 0
    | some i => simpa only [join,map_neg] using ih (ins i a) (-ins i b)

theorem join_skew (a b : Form I R) (ha : Skew a) (hb : Skew b) : Skew (join a b) := by
  intro u v i j
  induction u generalizing a b with
  | nil =>
    rcases i with (_|i) <;> rcases j with (_|j)
    · simp [join,join_zero]
    · simp only [List.nil_append,join,map_zero,neg_zero]
      simpa using (congrArg Neg.neg (join_neg v (ins j b) 0)).symm
    · simp only [List.nil_append,join,map_zero,neg_zero]
      simpa using join_neg v (ins i b) 0
    simp only [List.nil_append,join,map_neg,neg_neg]
    rw [ha.swap i j,hb.swap i j,join_neg]
  | cons k u ih =>
    cases k with
    | none => exact ih _ _ hb (forms I R).zero_mem
    | some l => exact ih _ _ (ha.ins l) ((forms I R).neg_mem (hb.ins l))

theorem join_map (v : List I) (a b : Form I R) : join a b (v.map some) = a v := by
  induction v generalizing a b with
  | nil => rfl
  | cons i v ih => exact ih _ _

theorem split_surjective : Surjective (split (I := I) (R := R)) := by
  rintro ⟨a,b⟩
  refine ⟨⟨_,join_skew a.val b.val a.property b.property⟩,?_⟩
  exact Prod.ext (Subtype.ext (funext fun v => join_map v _ _))
    (Subtype.ext (funext fun v => join_map v _ _))

def decomposition (h₂ : IsUnit (2:R)) : Space (Option I) R ≃ₗ[R] Space I R × Space I R :=
  LinearEquiv.ofBijective split ⟨split_injective h₂,split_surjective⟩

def delta (D : Frame I R) (w : Space I R) : Space I R := ⟨exterior D w,Skew.exterior w.property⟩

theorem split_delta (D : Frame (Option I) R) (w : Space (Option I) R) :
    (split (delta D w)).1 = delta (D ∘ some) (split w).1 := Subtype.ext (differential some D w)

theorem split_delta₂ (D : Frame (Option I) R) (w : Space (Option I) R) :
    (split (delta D w)).2.val = act (D none) (split w).1.val - exterior (D ∘ some) (split w).2.val := by
  change pull some (ins none (exterior D w)) = _
  rw [ins_exterior,map_sub,differential]
  rfl

end SharpPeriods.AlgebraicBundleForms.Alt
