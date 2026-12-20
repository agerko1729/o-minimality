module

public import PeriodSpecializationRoots.Rational

@[expose] public section

/-!
# From a Bernstein filtration to the rational V-index
-/

namespace SharpPeriods.SpecializationRoots

open Set Function AlgebraicBundleGrowth SpecializationDixmier SpecializationEuler SpecializationGraded

set_option autoImplicit false

noncomputable section

/-!
## Control of every interval of a rational filtration
-/

section kCompare

namespace PreV
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M} {i : Fin n}
variable (A : PreV P i)

theorem interval (a b : ℚ) : A.V a ≤ relative (A.stable b) (Ico (a-1) (b-1)) := by
  let m := A.grid.m
  have hh (t : ℕ) (j : ℤ) (c : ℚ) (hc : tick m j ≤ c) (ht : b ≤ tick m (j+t)) :
      A.V c ≤ relative (A.stable b) (Ico (c-1) (b-1)) := by
    induction t generalizing j c with
    | zero =>
      simp only [Nat.cast_zero,add_zero] at ht
      exact (A.decreasing (ht.trans hc)).trans (inflate _ _)
    | succ t ih =>
      by_cases h : b ≤ c
      · exact (A.decreasing h).trans (inflate _ _)
      have he : b ≤ tick m (j+1+t) := by rwa [show j+1+t=j+(t+1:ℕ) by omega]
      let y := tick m (j+1)
      by_cases hy : y ≤ c
      · exact ih (j+1) c hy he
      have hm : A.V y ≤ relative (A.stable b) (Ico (c-1) (b-1)) :=
        (ih (j+1) y le_rfl he).trans (subset _ (Ico_subset_Ico_left (by linarith)))
      intro v hv
      obtain ⟨d,k,hd,hk⟩ := A.nil c v hv
      apply flatten (A.stable y) (A.stable b) _ hm
      refine ⟨List.replicate k (c-1),?_,?_⟩
      · intro r hr
        have eq : r = c-1 := List.eq_of_mem_replicate hr
        exact ⟨eq.ge,by linarith⟩
      rw [power]
      exact A.grid.next j d (hc.trans_lt hd) hk
  obtain ⟨j,hj,_⟩ := covers A.grid.positive a
  obtain ⟨k,_,hk⟩ := covers A.grid.positive b
  apply hh (k+1-j).toNat j a hj
  exact hk.le.trans (div_le_div_of_nonneg_right (Int.cast_le.mpr (by omega)) (Nat.cast_nonneg _))

variable [CharZero K]
theorem characterize (a : ℚ) : relative (A.stable a) (Ici (a-1)) = A.V a := by
  apply le_antisymm _ (inflate _ _)
  intro v hv
  obtain ⟨b,hb⟩ := A.exhaustive v
  obtain ⟨l,hl,he⟩ := A.interval b a hb
  exact exclude _ _ _ (fun c hc => (hl c hc).2.not_ge) hv he

end PreV

end kCompare

/-!
## Functoriality under continuous Euler-equivariant maps
-/

section kMap

namespace PreV
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} {P : Weyl K n M} {i : Fin n}
variable (A : PreV P i)

variable [CharZero K] {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K n N}
  (B : PreV Q i) (f : M →ₗ[K] N) (he : ∀ v, euler Q i (f v) = f (euler P i v))

def Continuous := ∀ b, ∃ a, MapsTo f (A.V a) (B.V b)
def Preserves := ∀ a, MapsTo f (A.V a) (B.V a)

include he
theorem preserves (h : A.Continuous B f) : A.Preserves B f := by
  intro a v hv
  obtain ⟨b,hb⟩ := h a
  obtain ⟨l,hl,hc⟩ := A.interval a b hv
  rw [← B.characterize a]
  refine ⟨l,fun c hc => (hl c hc).1,?_⟩
  unfold product
  rw [intertwine he]
  exact hb hc

omit he
theorem unique {A' : PreV P i} (h : A.Continuous A' .id) (g : A'.Continuous A .id) : A.V = A'.V :=
  funext fun a => le_antisymm (A.preserves A' .id (fun _ => rfl) h a)
    (A'.preserves A .id (fun _ => rfl) g a)
end PreV

end kMap

/-!
## From a Bernstein filtration to the rational V-index
-/

section kClaims

structure Claims : Prop where
  initial : SpecializationInitial.Claims
  normalization : ∀ {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    {n : ℕ} {P : Weyl K n M} {i : Fin n} (T : Filtration P i) (F : Data T),
    Nonempty (PreV P i) ∧ ∀ a, (∃ j, T.V j ≤ F.normalize.V a) ∧ (∃ j, F.normalize.V a ≤ T.V j) ∧
    ∃ (b : ℚ) (k : ℕ), a < b ∧ MapsTo (factor (euler P i) (a-1)^k) (F.normalize.V a) (F.normalize.V b)
  functorial : ∀ {K M N : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] {n : ℕ} {P : Weyl K n M} {Q : Weyl K n N} {i : Fin n}
    (A : PreV P i) (B : PreV Q i) (f : M →ₗ[K] N),
    (∀ v, euler Q i (f v) = f (euler P i v)) → A.Continuous B f → A.Preserves B f

theorem verified : Claims where
  initial := SpecializationInitial.verified
  normalization _ F := ⟨⟨F.normalize⟩,fun a => ⟨F.deep a,F.level a,F.nilpotent a⟩⟩
  functorial A B f := A.preserves B f

end kClaims

end
end SharpPeriods.SpecializationRoots
