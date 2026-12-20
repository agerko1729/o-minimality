module

public import PeriodRationalHodge.Conjugate

@[expose] public section

/-!
# Betti conjugation commutes with rational morphisms, subspaces and quotients
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open Hodge
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {n : ℕ} {L : Set V}

variable (h : Full L)

theorem involution : Involutive (conjugate h) := by
  have e : (conjugate h).comp (conjugate h) = LinearMap.id := by
    refine determines h fun x hx => ?_
    exact (congrArg (conjugate h) (conjugate_mem h x hx)).trans (conjugate_mem h x hx)
  exact DFunLike.congr_fun e

theorem fractions_fixed : Fixes (fractions L) (conjugate h) := by
  rintro x ⟨n,hn,he⟩
  have e := conjugate_mem h _ he
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ] at e
  exact smul_right_injective V (Nat.cast_ne_zero.mpr hn.ne' : (n : ℂ) ≠ 0) e

theorem natural {M : Set W} (m : Full M) (f : V →ₗ[ℂ] W) (hf : MapsTo f L (fractions M)) (v : V) :
    conjugate m (f v) = f (conjugate h v) := by
  have e : (conjugate m).comp f = f.comp (conjugate h) := by
    refine determines h fun x hx => ?_
    exact (fractions_fixed m _ (hf hx)).trans (congrArg f (conjugate_mem h x hx)).symm
  exact DFunLike.congr_fun e v

variable (U T : Submodule ℂ V) (e : U ≤ T) (u : Rational L U) (t : Rational L T)

theorem restricts (x : T) : conjugate h x.val = (conjugate (quotient h T t).1 x).val :=
  natural (quotient h T t).1 h T.subtype (fun _ hx => integral L hx) x

theorem induces (x : T) :
    conjugate (full_grade U T e h u t) ((low U T).mkQ x) =
      (low U T).mkQ (conjugate (quotient h T t).1 x) :=
  natural (quotient h T t).1 (full_grade U T e h u t) (low U T).mkQ
    (fun v hv => integral _ ⟨v,hv,rfl⟩) x

end SharpPeriods.RationalHodge
