module

public import PeriodMarkedMotion.Frame

@[expose] public section

/-!
# Flat frames and the integral ambiguity of horizontal transport
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

namespace Family
variable (F : Family S n m)
open PathCocycles (Arc dlog Logs)
open RelativeBetti.Monodromy (entry)
open unitInterval
variable {x y : S} (γ : Path x y)
open PuncturePeriods (turn turn_ne)

theorem log_of_path (i : Fin n) (j : Fin m) (l : Arc ℂ)
    (hl : ∀ s,Complex.exp (l s)=F.ratio i j (γ s)) :
    F.period γ i j=l 1-l 0 :=
  (show Logs ((F.ratio i j).comp γ.toContinuousMap) l from hl).increment_eq

theorem flat_log {X : Type} [TopologicalSpace X] (g : C(X,S)) (A : X → ArrayLog n m)
    (h : Continuous A) (e : ∀ z i j,Complex.exp (A z i j)=F.ratio i j (g z))
    {u v : X} (δ : Path u v) :
    F.period (δ.map g.continuous)=A v-A u := by
  funext i j
  let l : Arc ℂ := ⟨fun t => A (δ t) i j,by fun_prop⟩
  rw [F.log_of_path (δ.map g.continuous) i j l (fun s => e _ i j)]
  change A (δ 1) i j-A (δ 0) i j=A v i j-A u i j
  rw [δ.target,δ.source]

theorem ambiguity (s : Cuts (F.distinct x)) (t : Cuts (F.distinct y)) (i : Fin n) (j : Fin m) :
    ∃ k : ℤ,t.logs j i=F.period γ i j+s.logs j i+(k:ℂ)*turn := by
  apply Complex.exp_eq_exp_iff_exists_int.mp
  rw [t.exp_logs,Complex.exp_add,F.exponential,s.exp_logs]
  exact (div_mul_cancel₀ _ (F.ratio_ne i j x)).symm

theorem integral (s : Cuts (F.distinct x)) (t : Cuts (F.distinct y)) (i : Fin n) :
    ∃ k : Fin m → ℤ,F.move γ (s.normalized i)=t.normalized i+shift F y (fun j => (k j:ℂ)) := by
  choose k hk using F.ambiguity γ s t i
  let z : Fin m → ℂ := fun j => k j
  have e : (fun j => t.logs j i)=F.period γ i+(fun j => s.logs j i)+turn • z :=
    funext fun j => (hk j).trans (by rw [mul_comm]; rfl)
  refine ⟨k,?_⟩
  change F.move γ (turn⁻¹ • (omega _ i-shift F x (fun j => s.logs j i)))=
    turn⁻¹ • (omega _ i-shift F y (fun j => t.logs j i))+shift F y z
  rw [map_smul,map_sub,transport,shift_along,e,shift_add,shift_add,shift_smul,← sub_sub,← sub_sub]
  simp only [smul_sub,inv_smul_smul₀ turn_ne,sub_add_cancel]

end Family


end SharpPeriods.MarkedMotion
