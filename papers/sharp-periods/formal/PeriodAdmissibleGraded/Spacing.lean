module

public import PeriodAdmissibleGraded.Levels

@[expose] public section

/-!
# Separated weight labels and monodromy of degree minus two
-/

noncomputable section

namespace SharpPeriods.AdmissibleGraded

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open AdmissibleWeights

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}

def Spaced (c : Fin l → ℤ) := ∀ i j, i < j → c i+2 ≤ c j

theorem predecessor (h : Chain N W c) (hg : Spaced c) (i : Fin l) :
    W i.castSucc ≤ level W c (c i-2) := by
  have step (j : Fin (l+1)) (e : j ≤ i.castSucc) : W j ≤ level W c (c i-2) := by
    cases j using Fin.cases with
    | zero => rw [h.first];exact bot_le
    | succ j => exact inside W c j _ (by have := hg j i (Nat.lt_of_succ_le e);omega)
  exact step _ le_rfl

theorem spaced (h : Chain N W c) (hg : Spaced c) (hN : Trivial N W) : Drops N W c :=
  fun i _ hv => predecessor h hg i (hN i hv)

theorem simple (hd : N = 0) : Drops N W c := by
  subst N
  intro i v _
  exact Submodule.zero_mem _

theorem parity (hc : StrictMono c) (u : ℤ) (ht : ∀ i, (c i)%2 = u%2) : Spaced c := by
  intro i j hi
  have := hc hi
  have := ht i
  have := ht j
  omega

end SharpPeriods.AdmissibleGraded
