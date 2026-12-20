module

public import PeriodSchmidSplit.Edge

@[expose] public section

/-!
# The two embeddings of a homogeneous piece in the rescaled pure structure
-/

noncomputable section

namespace SharpPeriods.SchmidSplit

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}


variable {n : ℕ} {P : Pieces r n} {D A B : Mat r} {E : Type} [AddCommGroup E] [Module ℂ E]
  {k : ℤ}

structure Grade (P : Pieces r n) (D A B : Mat r) (E : Type) [AddCommGroup E] [Module ℂ E] (k : ℤ) where
  system : System P D A B
  f : E →ₗ[ℂ] Vec r
  g : E →ₗ[ℂ] Vec r
  injectF : Injective f
  injectG : Injective g
  J : Module.End ℂ E
  fJ : ∀ v,f (J v)=invariant P A *ᵥ f v
  gJ : ∀ v,g (J v)=invariant P A *ᵥ g v
  first : ∀ v,A *ᵥ f v=(k:ℝ) • f v
  second : ∀ v,B *ᵥ g v=(k:ℝ) • g v

namespace Grade
variable (S : Grade P D A B E k)

def upper (p : ℤ) := (P.top p).comap S.f
def lower (q : ℤ) := (P.bottom q).comap S.g
abbrev band (p q : ℤ) := S.upper p ⊓ S.lower q

theorem down : Antitone S.upper := fun _ _ e => Submodule.comap_mono (P.down e)
theorem up : Monotone S.lower := fun _ _ e => Submodule.comap_mono (P.up e)

theorem stable {p q : ℤ} {v : E} (t : v∈S.band p q) : S.J v∈S.band p q := by
  change S.f (S.J v)∈P.top p ∧ S.g (S.J v)∈P.bottom q
  rw [S.fJ,S.gJ]
  exact ⟨P.preserves _ S.system.moves t.1,P.preserves _ S.system.moves t.2⟩

def reduce (t : ℤ) (v : E) := S.J v - (t:ℂ) • v

theorem keep {p q : ℤ} {v : E} (t : ℤ) (h : v∈S.band p q) : S.reduce t v∈S.band p q :=
  Submodule.sub_mem _ (S.stable h) (Submodule.smul_mem _ _ h)

theorem real (t : ℤ) (v : Vec r) : (t:ℂ) • v=(t:ℝ) • v := by
  rw [Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]

theorem forward (i : Fin n) {q : ℤ} {v : E} (t : v∈S.band i.val q) :
    S.reduce (2*i.val-k) v∈S.band (i.val+1) q := by
  have m := S.keep (2*i.val-k) t
  refine ⟨fun j e => ?_,m.2⟩
  by_cases h : j=i
  swap
  · exact m.1 j (by have := Fin.val_ne_of_ne h;omega)
  subst j
  rw [reduce,map_sub,map_smul,S.fJ,mulVec_sub,mulVec_smul,S.system.forward_end i k t.1 (S.first _),real]
  simp

theorem backward (j : Fin n) {p : ℤ} {v : E} (t : v∈S.band p (j.val+1)) :
    S.reduce (2*j.val+k) v∈S.band p j.val := by
  have m := S.keep (2*j.val+k) t
  refine ⟨m.1,fun i e => ?_⟩
  by_cases h : i=j
  swap
  · exact m.2 i (by have := Fin.val_ne_of_ne h;omega)
  subst i
  rw [reduce,map_sub,map_smul,S.gJ,mulVec_sub,mulVec_smul,S.system.backward_end j k t.2 (S.second _),real]
  simp
end Grade


end SharpPeriods.SchmidSplit
