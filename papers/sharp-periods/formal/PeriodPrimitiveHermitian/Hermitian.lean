module

public import PeriodPrimitiveBetti.Theorem
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Hermitian symmetry from the primitive positivity identities
-/

noncomputable section

namespace SharpPeriods.PrimitiveHermitian

open Function Set Module
open Hodge.Decomposition (HodgeStructure)
open RationalHodge (conjugate fractions)
open scoped Classical ComplexOrder
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} {n : ℕ}
   (Q : V →ₗ⋆[ℂ] Dual ℂ V) (bar : V →ₗ⋆[ℂ] V) (H : Fin (n+1) → Submodule ℂ V)


theorem smul₁ (a : ℂ) (x y : V) : Q (a • x) y=star a*Q x y := by simp [map_smulₛₗ]
theorem smul₂ (a : ℂ) (x y : V) : Q x (a • y)=a*Q x y := by simp

def Sign := ∀ (i : Fin (n+1)) (x : V),x∈H i → x≠0 → 0<(-1:ℝ)^i.val • Q x x
def Orthogonal := ∀ i j,i≠j → ∀ x∈H i,∀ y∈H j,Q x y=0

theorem diagonal (t : Sign Q H) {i : Fin (n+1)} {x : V} (u : x∈H i) :
    star (Q x x)=Q x x := by
  by_cases v : x=0
  · simp [v]
  have b := (RCLike.pos_iff.mp (t i x u v)).2
  change ((-1:ℝ)^i.val • Q x x).im=0 at b
  rw [Complex.smul_im,smul_eq_mul,mul_eq_zero] at b
  exact Complex.conj_eq_iff_im.mpr (b.resolve_left (pow_ne_zero _ (by norm_num)))

theorem same (t : Sign Q H) {i : Fin (n+1)} {x y : V} (u : x∈H i) (v : y∈H i) :
    star (Q x y)=Q y x := by
  have w := diagonal Q H t ((H i).add_mem u v)
  have z := diagonal Q H t ((H i).add_mem u ((H i).smul_mem Complex.I v))
  have b : star Complex.I= -Complex.I := Complex.conj_I
  simp only [map_add,LinearMap.add_apply,smul₁,smul₂,star_add,star_mul,b,star_neg,
    diagonal Q H t u,diagonal Q H t v] at w z
  linear_combination (norm := (ring_nf; simp [Complex.I_sq])) w/2 + (Complex.I/2)*z

theorem herm (t : Sign Q H) (o : Orthogonal Q H) (s : (⨆ i,H i)=⊤) (x y : V) :
    star (Q x y)=Q y x := by
  have a (v : V) : v∈⨆ i,H i := by rw [s];exact Submodule.mem_top
  refine Submodule.iSup_induction H (motive:=fun x => star (Q x y)=Q y x) (a x)
    (fun i u hu => ?_) (by simp) (by intros; simp_all only [map_add,LinearMap.add_apply,star_add])
  refine Submodule.iSup_induction H (motive:=fun y => star (Q u y)=Q y u) (a y)
    (fun j v hv => ?_) (by simp) (by intros; simp_all only [map_add,LinearMap.add_apply,star_add])
  by_cases e : i=j
  · subst j;exact same Q H t hu hv
  rw [o _ _ e _ hu _ hv,o _ _ (Ne.symm e) _ hv _ hu,star_zero]


end SharpPeriods.PrimitiveHermitian
