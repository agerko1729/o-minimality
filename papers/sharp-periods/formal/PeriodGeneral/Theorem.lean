module

public import PeriodGeneral.System
public import PeriodRealized.Estimates
public import PeriodRealized.Languages
public import PeriodSpread.Theorem

@[expose] public section

/-!
# Uniform sharpness for intermediate period languages
-/

namespace SharpPeriods.General

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Period languages enlarged by transported Gauss–Manin branches
-/

section Language

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Stokes.Description Volumes
open SharpPeriods.Bundle (related Stratum)
open Converse

/-- Complex pairings are recorded in real and imaginary coordinates.
The incidences can encode arbitrary semialgebraic branch restrictions. -/
inductive Branch : (n : ℕ) → Set (RealSpace n) → Prop
  | patch {n a k r v : ℕ} {A : Affine n a} {Y : Descent.LocalCoeffs n a r} {W : Set (RealSpace (Descent.size k n a))}
      {Q : Fin v → Fin r → Fraction (n+a)} {f : RealSpace k → Space v} :
      Admissible A Y → Described (· ∈ W) → MapsTo Grid.join W A.part →
      Descent.Single A Y W Q f → Branch _ (Descent.graph W f)
  | stratum {j k v : ℕ} {S : Stratum j v} {U : Set (RealSpace (k+(j+j)))} {f : RealSpace k → Space v} :
      Certified S → Described (· ∈ U) → (∀ x p, related U x p → p ∈ S.base) →
      S.Single U f → Branch _ (Bundle.graph U f)

theorem Branch.definable {n : ℕ} {X : Set (RealSpace n)} (h : Branch n X) : Def Leaves X := by
  cases h with
  | patch h hW hm hf => exact h.graph hW hm hf
  | stratum h hW hm hf => exact h.graph hW hm hf

/-- Numerical tags only name the generators. Estimates apply
in the filtration produced by the conclusion. -/
def Branches : Assignment := fun n X F D => F = n ∧ D = 1 ∧ Branch n X

theorem branches : Included Branches Leaves := of_atoms fun _ _ _ _ hx => hx.2.2.definable

theorem Branch.atom {n : ℕ} {X : Set (RealSpace n)} (h : Branch n X) : Def Branches X :=
  Language.definable_of_cost (Cost.atom (show Branches n X n 1 from ⟨rfl,rfl,h⟩))

def Generators (K : ℕ → ℕ) : Assignment := Templates.Together (Realized.Generators K) Branches

theorem scope (K : ℕ → ℕ) : Common.Scope (Generators K) :=
  (Realized.scope_periods K).together ((Common.in_box_iff _).mpr branches)

theorem intermediate (K : ℕ → ℕ) (L : Assignment)
    (hlo : Included (Realized.Projective K) L) (hhi : Included L (Generators K)) : Realized.Conclusion L :=
  Realized.conclusion ((Realized.scope_projective K).between (scope K) hlo hhi)

theorem selected {R : Assignment} (h : ∀ n X F D, R n X F D → Branch n X)
    (L : Assignment) (hs : Common.Scope L) : Realized.Conclusion (Templates.Together L R) :=
  Realized.conclusion (hs.together ((Common.in_box_iff _).mpr (of_atoms fun n X F D hx => (h n X F D hx).definable)))

theorem sharp (K : ℕ → ℕ) : Realized.Conclusion (Generators K) := Realized.conclusion (scope K)

end Language

/-!
## Admissibility from algebraic smooth charts
-/

section Smooth

open AlgebraicChart Descent

variable {n a r : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r}

theorem of_smooth (hs : Semialgebraic A) (ht : Spread.Geometric A Y) : Admissible A Y :=
  ⟨hs,ht.intrinsic⟩

end Smooth

/-!
## Uniform sharpness for intermediate period languages
-/

section Claims

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Stokes.Description Volumes
open SharpPeriods.Bundle (Stratum)
open Converse

structure Claims : Prop where
  chart : ∀ n a r (A : Affine n a) (Y : Descent.LocalCoeffs n a r), Semialgebraic A →
    (Spread.Geometric A Y ∨ Cartan.Geometric A Y ∨ Gauss.Geometric A Y ∨ Descent.Intrinsic A Y) →
    Descent.GraphsOn A Y 1
  stratum : ∀ j v k (S : Stratum j v) (U : Set (RealSpace (k+(j+j)))) (f : RealSpace k → Space v),
    Certified S → Described (· ∈ U) → (∀ x p, Bundle.related U x p → p ∈ S.base) →
    S.Single U f → Def Leaves (Bundle.graph U f)
  stratified : ∀ k d (X : Set (RealSpace k)) (V : RealSpace k → RealSpace d → Prop),
    Presented X V → Def Leaves (Continuation.outputs X V)
  sharp : ∀ K, Realized.Conclusion (Generators K)
  intermediate : ∀ K L, Included (Realized.Projective K) L → Included L (Generators K) → Realized.Conclusion L

theorem verified : Claims where
  chart _ _ _ _ _ hs h := by
    rcases h with h | h | h | h
    · exact (of_smooth hs h).unrestricted
    · exact (of_cartan hs h).unrestricted
    · exact (of_gauss hs h).unrestricted
    · exact (Admissible.mk hs h).unrestricted
  stratum _ _ _ _ _ _ h hu hb hf := h.graph hu hb hf
  stratified _ _ _ _ h := h.definable
  sharp := sharp
  intermediate := intermediate

end Claims

end
end SharpPeriods.General
