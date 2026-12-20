module

public import PeriodRelativeBettiImage.PairMap

@[expose] public section

/-!
# Acyclicity of the comparison cone implies a quasi-isomorphism
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace PairMap

variable {K L : CochainComplex Mod ℕ} (f : K ⟶ L) (h : Acyclic f)

include h in
theorem data (n : ℕ) (a : K.X (n+1)) (b : L.X n)
    (ha : K.d (n+1) (n+2) a = 0) (hb : f.f (n+1) a = L.d n (n+1) b) :
    ∃ c, K.d n (n+1) c = a ∧ f.f n c - b ∈ (L.d (sh.prev n) n).hom.range := by
  obtain ⟨v,hv⟩ := h n (a,b) ((closes f n a b).mpr ⟨ha,hb⟩)
  cases n with
  | zero =>
    refine ⟨v,congrArg Prod.fst hv,?_⟩
    have he : f.f 0 v = b := congrArg Prod.snd hv
    rw [he,sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    refine ⟨v.1,congrArg Prod.fst hv,?_⟩
    have he : f.f (n+1) v.1 - L.d n (n+1) v.2 = b := congrArg Prod.snd hv
    rw [show sh.prev (n+1) = n from sh.prev_eq' rfl,← he,sub_sub_cancel]
    exact ⟨_,rfl⟩

private theorem short {S T : Kronecker.Short ℂ} (g : S ⟶ T)
    (hi : ∀ a : S.X₂, S.g a = 0 → g.τ₂ a ∈ T.f.hom.range → a ∈ S.f.hom.range)
    (hs : ∀ b : T.X₂, T.g b = 0 → ∃ a : S.X₂, S.g a = 0 ∧ g.τ₂ a - b ∈ T.f.hom.range) :
    ShortComplex.QuasiIso g := by
  rw [ShortComplex.quasiIso_iff,ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply (injective_iff_map_eq_zero (ShortComplex.homologyMap g).hom).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Kronecker.onto S x
    rw [Kronecker.class_map,Kronecker.cls_zero] at hx
    exact (Kronecker.cls_zero _ _).mpr (hi _ a.2 hx)
  · intro x
    obtain ⟨b,rfl⟩ := Kronecker.onto T x
    obtain ⟨a,ha,he⟩ := hs b.val b.2
    refine ⟨Kronecker.cls S ⟨a,ha⟩,?_⟩
    rw [Kronecker.class_map,← sub_eq_zero,← map_sub,Kronecker.cls_zero]
    exact he

include h in
theorem quasi (h₀ : ∀ x, f.f 0 x = 0 → x = 0) : QuasiIso f := by
  refine ⟨fun j => ?_⟩
  rw [quasiIsoAt_iff' f (sh.prev j) j (j+1) rfl (sh.next_eq' rfl)]
  apply short
  · change ∀ a, K.d j (j+1) a = 0 → f.f j a ∈ (L.d (sh.prev j) j).hom.range →
      a ∈ (K.d (sh.prev j) j).hom.range
    cases j with
    | zero =>
      rintro a _ ⟨b,hb⟩
      rw [L.shape _ _ (by simp)] at hb
      rw [h₀ a hb.symm]
      exact Submodule.zero_mem _
    | succ n =>
      rw [show sh.prev (n+1) = n from sh.prev_eq' rfl]
      rintro a ha ⟨b,hb⟩
      obtain ⟨c,hc,_⟩ := data f h n a b ha hb.symm
      exact ⟨c,hc⟩
  · intro b hb
    exact data f h j 0 b (map_zero _) ((map_zero _).trans hb.symm)

end PairMap

end SharpPeriods.RelativeBetti.Image
