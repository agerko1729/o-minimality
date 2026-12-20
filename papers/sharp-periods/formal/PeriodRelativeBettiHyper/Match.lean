module

public import PeriodRelativeBettiHyper.Simple
public import PeriodHypercover.Matching

@[expose] public section

/-!
# Coskeleta of augmented simplicial schemes on analytic complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open CategoryTheory Schemes Hypercover
open scoped Schemes Classical

namespace Coskeleton

variable {N k n m : ℕ} (D : Truncated N) (hk : k ≤ N)

def act (u : Arrow m n) : C(D.Match hk n,D.Match hk m) where
  toFun z := ⟨fun i v => z.1 i (u.comp v),fun hi hj f g => z.2 hi hj f (u.comp g)⟩
  continuous_toFun := (continuous_pi fun j => continuous_pi fun f =>
    Truncated.continuous_entry (Nat.le_of_lt_succ j.2) (u.comp f)).subtype_mk _

abbrev diagram : Simple where
  space j := TopCat.of (D.Match hk j)
  act := act D hk
  identity _ _ := rfl
  compose _ _ _ := rfl

abbrev object := (diagram D hk).obj

def restrict {j : ℕ} (h : j ≤ k) : C(D.Match hk n,D.Match (h.trans hk) n) where
  toFun z := ⟨fun i v => D.entry z.1 ((Nat.le_of_lt_succ i.2).trans h) v,
    fun a b => z.2 (a.trans h) (b.trans h)⟩
  continuous_toFun := (continuous_pi fun i => continuous_pi fun f =>
    Truncated.continuous_entry ((Nat.le_of_lt_succ i.2).trans h) f).subtype_mk _

def forget {j : ℕ} (h : j ≤ k) : (object D hk).Hom (object D (h.trans hk)) where
  app _ := restrict D hk h
  natural _ _ _ := rfl

def original (hn : n ≤ k) : Point (D.X n) ≃ₜ D.Match hk n where
  toFun := D.faces hk (hn.trans hk)
  invFun z := D.entry z.1 hn OrderHom.id
  left_inv x := by
    change x ≫ D.map _ _ _ = x
    rw [D.id',Category.comp_id]
  right_inv z := Subtype.ext (funext fun i => funext fun f =>
    (z.2 (Nat.le_of_lt_succ i.2) hn f OrderHom.id).symm)
  continuous_toFun := D.continuous_faces hk _
  continuous_invFun := Truncated.continuous_entry _ _

theorem original_act (hm : m ≤ k) (hn : n ≤ k) (u : Arrow m n) (z : Point (D.X n)) :
    act D hk u (original D hk hn z) = original D hk hm (along (D.map (hm.trans hk) (hn.trans hk) u) z) := by
  apply Subtype.ext
  funext i f
  change z ≫ D.map _ _ (u.comp f) = (z ≫ _) ≫ _
  rw [D.comp' _ (hm.trans hk),Category.assoc]

def indexZero (n : ℕ) : Arrow 0 n := ⟨Fin.elim0,fun i => i.elim0⟩

instance : Subsingleton (Arrow 0 n) := ⟨fun _ _ => DFunLike.ext _ _ fun i => i.elim0⟩

def pad (n : ℕ) (i : Fin 1) : Arrow i.val n :=
  Fin.cases (indexZero n) (fun u => u.elim0) i

theorem coherentZero (x : D.Tuple 0 n) : D.Compatible (Nat.zero_le N) x := by
  intro i j hi hj f g
  have ei : i = 0 := by omega
  have ej : j = 0 := by omega
  subst i;subst j
  rw [Subsingleton.elim f OrderHom.id,D.id']
  exact (Category.comp_id _).symm

def raiseZero (n : ℕ) : C(D.Match (Nat.zero_le N) n,D.Match (Nat.zero_le N) (n+1)) where
  toFun z := ⟨fun i _ => z.1 i (pad n i),coherentZero D _⟩
  continuous_toFun := (continuous_pi fun i => continuous_pi fun _ =>
    Truncated.continuous_entry (Nat.le_of_lt_succ i.2) (pad n i)).subtype_mk _

theorem initial : (object D (Nat.zero_le N)).Exact := by
  apply Object.split _ (raiseZero D)
  · intro n z
    apply Subtype.ext
    funext i f
    have e : i = 0 := by omega
    subst i
    exact congrArg (D.entry z.val le_rfl) (Subsingleton.elim (α := Arrow 0 _) (pad n 0) f)
  intro n j z
  apply Subtype.ext
  funext i f
  have e : i = 0 := by omega
  subst i
  exact congrArg (D.entry z.val le_rfl) (Subsingleton.elim (α := Arrow 0 _) (pad (n+1) 0) ((skip j).comp (pad n 0)))

end Coskeleton

end SharpPeriods.Hyperdescent
