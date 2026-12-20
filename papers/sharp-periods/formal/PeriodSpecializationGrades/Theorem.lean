module

public import PeriodSpecializationGrades.Bands

@[expose] public section

/-!
# Arithmetic holonomicity of every specialization grade
-/

namespace SharpPeriods.SpecializationGrades

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## The underlying differential modules of rational specialization
-/

section gExponents

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)

theorem tangent (a : ℚ) : P.tail.Stable (A.V a) :=
  fun i _ hv => A.stable a _ (.inr (.inr ⟨i,rfl⟩)) _ hv

def above (a : ℚ) := ⨆ b : Ioi a,A.V b.val

theorem enter {a b : ℚ} (h : a < b) : A.V b ≤ above A a := le_iSup (fun t : Ioi a => A.V t.val) ⟨b,h⟩

theorem leaves (a : ℚ) : above A a ≤ A.V a := iSup_le fun b => A.decreasing b.prop.le

theorem higher_step (a : ℚ) : ∃ b,a < b ∧ above A a = A.V b := by
  obtain ⟨j,hj,hk⟩ := SpecializationRoots.covers A.grid.positive a
  exact ⟨_,hk,le_antisymm (iSup_le fun b => A.grid.next j _ (hj.trans_lt b.prop)) (enter A hk)⟩

theorem higher_stable (a : ℚ) : P.tail.Stable (above A a) := by
  obtain ⟨b,_,hb⟩ := higher_step A a
  rw [hb]
  exact tangent A b

abbrev Gr (a : ℚ) := ↥((A.V a).map (above A a).mkQ)
def piece (a : ℚ) : Weyl K n (Gr A a) := slice P.tail (tangent A a) (higher_stable A a)

variable [CharZero K] [IsAlgClosed K] [Uncountable K] (h : Regular P)
include h

theorem between {U L : Submodule K M} (hu : P.tail.Stable U) (hl : P.tail.Stable L)
    {a b : ℚ} (ha : U ≤ A.V a) (hb : A.V b ≤ L) : Regular (slice P.tail hu hl) := by
  obtain ⟨c,_,he,l,hr⟩ := SpecializationInitial.exists_rational P h.holonomic h.criterion ∅
  let T := SpecializationInitial.generated P c
  let F : Data T := ⟨l,hr,he⟩
  let B := normalize c F
  have ht : Regular T.gr := ⟨SpecializationInitial.criterion _ _ _ he h.criterion,T.holonomic h.holonomic⟩
  rw [A.unique B] at ha hb
  obtain ⟨j,hj⟩ := F.level a
  obtain ⟨k,hk⟩ := F.deep b
  exact part T hu hl F ht (ha.trans hj) (hk.trans hb)

theorem interval (a b : ℚ) : Regular (slice P.tail (tangent A a) (tangent A b)) :=
  between A h _ _ le_rfl le_rfl

theorem arithmetic (a : ℚ) : Regular (piece A a) :=
  between A h _ _ le_rfl (enter A (show a < a+1 by linarith))

end gExponents

/-!
## Arithmetic holonomicity of every specialization grade
-/

section gClaims

structure Claims : Prop where
  graph : SpecializationGraph.Claims
  band : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
    (A : KM P) [CharZero K] [IsAlgClosed K] [Uncountable K], Regular P →
      ∀ a b, Regular (slice P.tail (tangent A a) (tangent A b))
  coordinate : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
    (A : KM P) [CharZero K] [IsAlgClosed K] [Uncountable K], Regular P → ∀ a, Regular (piece A a)
  polynomial : ∀ {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M)
    (p : MvPolynomial (Fin n) K) [CharZero K] [IsAlgClosed K] [Uncountable K], Regular P →
      ∃ A : KM (SpecializationGraph.direct P p), ∀ a, Regular (piece A a)

theorem verified : Claims where
  graph := SpecializationGraph.verified
  band := @interval
  coordinate := @arithmetic
  polynomial P p _ _ _ h := by
    obtain ⟨A⟩ := SpecializationGraph.canonical P p h
    exact ⟨A,arithmetic A (SpecializationGraph.regular P p h)⟩

end gClaims

end
end SharpPeriods.SpecializationGrades
