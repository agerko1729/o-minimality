module

public import PeriodSpecializationPush.Relation

@[expose] public section

/-!
# An integral filtration containing both witnesses and the chosen section
-/

namespace SharpPeriods.SpecializationPush

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Either the derivative or the coordinate as the map of a two-term complex
-/

section pAxis

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K (n+1) M)

structure Axis (D : Module.End K M) where
  x : Symbol (n+1)
  d : Symbol (n+1)
  eq : P.action d = D
  sign : ℤ
  square : sign*sign=1
  bracket : Tower.bracket D (sign • P.action x) = 1
  fx : P.tail.Invariant (P.action x)
  fd : P.tail.Invariant D
  full : ∀ i, i = x ∨ i = d ∨ ∃ j, move j = i

theorem invariant : P.tail.Invariant (P.x 0) := by
  rintro (i|i)
  · exact P.xx _ _
  · apply Commute.symm
    apply sub_eq_zero.mp
    change Tower.bracket (P.d i.succ) (P.x 0) = 0
    simp [P.dx]

theorem covers (i : Symbol (n+1)) : i = .inl 0 ∨ i = .inr 0 ∨ ∃ j, move j = i := by
  rcases i with i | i
  · exact Fin.cases (.inl rfl) (fun j => .inr (.inr ⟨.inl j,rfl⟩)) i
  · exact Fin.cases (.inr (.inl rfl)) (fun j => .inr (.inr ⟨.inr j,rfl⟩)) i

def integration : Axis P (P.d 0) where
  x := .inl 0
  d := .inr 0
  eq := rfl
  sign := 1
  square := by decide
  bracket := by simp [Weyl.action,P.dx]
  fx := invariant P
  fd := P.invariant
  full := covers

def restriction : Axis P (P.x 0) where
  x := .inr 0
  d := .inl 0
  eq := rfl
  sign := -1
  square := by decide
  bracket := by
    rw [neg_one_smul]
    change P.x 0 * (-P.d 0) - (-P.d 0) * P.x 0 = 1
    rw [mul_neg,neg_mul,neg_sub_neg]
    exact (P.dx _ _).trans (ite_eq_left rfl)
  fx := P.invariant
  fd := invariant P
  full i := by rcases covers i with h | h | h <;> tauto

end pAxis

/-!
## Transporting the normal Weyl pair to each spread-out coefficient ring
-/

section pPair

open SpecializationOperators SpecializationTails

namespace Axis

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
  {D : Module.End K M} (A : Axis P D) (R : Subring K)

def X := A.sign • P.action A.x

theorem x_apply (v : M) : A.X v = A.sign • P.action A.x v := rfl

theorem reverse (v : M) : P.action A.x v = A.sign • A.X v := by rw [x_apply,← mul_smul,A.square,one_smul]

theorem invariant : P.tail.Invariant A.X := by
  intro i
  apply LinearMap.ext
  intro v
  change A.X (P.tail.action i v) = P.tail.action i (A.X v)
  rw [x_apply,x_apply,map_zsmul]
  exact congrArg (A.sign • ·) (DFunLike.congr_fun (A.fx i).eq v)

def pair : Pair R M where
  X := A.X.restrictScalars R
  D := D.restrictScalars R
  bracket v := DFunLike.congr_fun A.bracket v

theorem free : (A.pair R).Free (generators P.tail R) := by
  rintro f ⟨i,rfl⟩
  exact ⟨LinearMap.ext fun v => DFunLike.congr_fun (A.invariant i).symm.eq v,
    LinearMap.ext fun v => DFunLike.congr_fun (A.fd i).symm.eq v⟩

theorem acts {S : Submodule R M} (hx : Set.MapsTo A.X S S) (hd : Set.MapsTo D S S)
    (h : SpecializationCenter.Stable P.tail R S) : SpecializationCenter.Stable P R S := by
  intro i v hv
  rcases A.full i with rfl | rfl | ⟨j,rfl⟩
  · rw [A.reverse]
    exact S.toAddSubgroup.zsmul_mem (hx hv) _
  · rw [A.eq]
    exact hd hv
  · change (P.action ∘ move) j v ∈ S
    rw [lift_action]
    exact h j _ hv

theorem stable {S : Submodule R M} (h : SpecializationOperators.Stable ((A.pair R).full (generators P.tail R)) S) :
    SpecializationCenter.Stable P R S :=
  A.acts R (h _ (Set.mem_insert _ _)) (h _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    ((stable_iff _ _ _).mp (h.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))

theorem shift (j : ℕ) (v : M) :
    (A.pair R).shift j (A.sign^j • v) = (P.action A.x ^ j) v := by
  rw [Pair.up]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',pow_succ' A.sign,mul_smul,Module.End.mul_apply,map_zsmul,ih]
    change A.X (A.sign • _) = _
    rw [map_zsmul,← reverse,pow_succ',Module.End.mul_apply]

theorem lower (j : ℕ) (v : M) :
    (A.pair R).shift (-↑j) v = (P.action A.d ^ j) v := by
  rw [Pair.down,A.eq]
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih]; rfl

end Axis

end pPair

/-!
## An integral filtration containing both witnesses and the chosen section
-/

section pLayer

open SpecializationOperators SpecializationTails
open scoped Classical

namespace Axis
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
  {D : Module.End K M} (A : Axis P D) (J : Model P) (v : M)

abbrev t := (A.pair J.R).base (generators P.tail J.R)
def layer := SpecializationOperators.hull (A.t J) (insert v J.finite.choose)

theorem layer_finite : Generated (A.t J) (A.layer J v) := generated_hull _ _

theorem layer_stable : SpecializationOperators.Stable (A.t J) (A.layer J v) :=
  SpecializationOperators.stable_hull _ _

theorem preserved : SpecializationCenter.Stable P.tail J.R (A.layer J v) :=
  (stable_iff _ _ _).mp ((A.pair J.R).horizontal (A.layer_stable J v))

theorem anchor : v ∈ A.layer J v := inside _ _ _ (Finset.mem_insert_self _ _)

theorem covers : J.L ≤ ⨆ k, (A.pair J.R).V (A.layer J v) k := by
  let W := A.pair J.R
  let B := A.layer J v
  have ht := W.total (A.free J.R) (A.layer_stable J v)
  apply J.finite.choose_spec.2 _ (A.stable _ ht)
  intro x hx
  have he : x ∈ B := inside _ _ _ (Finset.mem_insert_of_mem hx)
  exact (le_iSup (W.V B) 0) (W.bottom B he)

theorem strict : ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    let W := A.pair J.R
    let B := A.layer J v
    (∀ k : ℤ, primeFree (W.V B k) (⨆ j, W.V B j) p) ∧
      (∀ (i j : ℕ) (u : M), u ∈ modp (W.low B i) B p → u ∈ modp (W.low B (-↑j)) B p →
        ∃ w ∈ B, u - p • w ∈ D.range) := by
  have := J.generated.noetherian
  exact SpecializationTails.verified.simultaneous _ _ (A.pair J.R) _ (Set.finite_range _)
    (compatible P.tail J.R) (A.free J.R) (A.layer J v) (A.layer_stable J v) (A.layer_finite J v)

end Axis

end pLayer

end
end SharpPeriods.SpecializationPush
