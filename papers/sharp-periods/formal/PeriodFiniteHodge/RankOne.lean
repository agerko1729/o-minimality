module

public import PeriodFiniteHodge.Form

@[expose] public section

/-!
# Monodromy of a geometric system of rank at most one consists only of signs
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open Hodge RationalHodge
variable {V T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup T] [Module ℂ T]
  {L : Set V} {M : Set T}

theorem signs (h : Full L) (d : finrank ℂ V ≤ 1) (f : V ≃ₗ[ℂ] V) (g : Agrees f L L) :
    f = LinearEquiv.refl ℂ V ∨ f = LinearEquiv.neg ℂ := by
  obtain ⟨n,E,he⟩ := h
  have hn : n ≤ 1 := by simpa only [← E.finrank_eq,finrank_pi,Fintype.card_fin] using d
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · left
    refine LinearEquiv.ext fun x => E.symm.injective ?_
    exact Subsingleton.elim _ _
  let u := E 1
  have hu : u ≠ 0 := by
    intro e
    have e' := congrFun (E.injective (e.trans (map_zero E).symm)) 0
    exact one_ne_zero e'
  have eq (w : Vec 1) : E w = w 0 • u := by
    rw [← map_smul]
    congr 1
    funext i
    simp [Subsingleton.elim i (0 : Fin 1)]
  have mem : u ∈ L := by
    rw [he]
    refine ⟨1,?_⟩
    change E (intVector 1) = E 1
    congr 1
    funext j
    exact Int.cast_one
  have get (v : V) (hv : v ∈ L) : ∃ k : ℤ, v = (k : ℂ) • u := by
    rw [he] at hv
    obtain ⟨c,rfl⟩ := hv
    exact ⟨c 0,eq _⟩
  obtain ⟨k,hk⟩ := get _ ((g u).mpr mem)
  obtain ⟨m,hm⟩ := get _ ((g (f.symm u)).mp (by rwa [f.apply_symm_apply]))
  have hp : (m : ℂ) * (k : ℂ) = 1 := by
    apply smul_left_injective ℂ hu
    dsimp only
    rw [mul_smul,← hk,← map_smul,← hm,f.apply_symm_apply,one_smul]
  have p : m * k = 1 := by exact_mod_cast hp
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp p with ⟨_,rfl⟩ | ⟨_,rfl⟩
  · left
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨w,rfl⟩ := E.surjective x
    rw [eq,map_smul,hk,Int.cast_one,one_smul,LinearEquiv.refl_apply]
  right
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨w,rfl⟩ := E.surjective x
  rw [eq,map_smul,hk,Int.cast_neg,Int.cast_one,neg_one_smul,smul_neg,LinearEquiv.neg_apply]

open CategoryTheory AlgebraicGeometry GeometricPeriods
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

theorem small (d : ∀ x, finrank ℂ (MixedComparison.V P x) ≤ 1) : FiniteMonodromy P := by
  intro x
  refine (Set.toFinite {LinearEquiv.refl ℂ (MixedComparison.V P x),LinearEquiv.neg ℂ}).subset ?_
  rintro _ ⟨γ,rfl⟩
  exact signs (P.lattice.full x) (d x) (Move P γ) (RationalHodge.lattice P γ 1 γ.target)

end SharpPeriods.FiniteHodge
