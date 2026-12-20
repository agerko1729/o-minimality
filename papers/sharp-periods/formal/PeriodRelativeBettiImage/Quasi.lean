module

public import PeriodRelativeBettiImage.Opens
public import PeriodRelativeBetti.Universal
public import Mathlib.Algebra.Homology.QuasiIso

@[expose] public section

/-!
# Surjective cochain maps with acyclic kernel
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {K L : CochainComplex Mod ℕ} (f : K ⟶ L)

theorem commute (i j : ℕ) (a : K.X i) : L.d i j (f.f i a) = f.f j (K.d i j a) :=
  ConcreteCategory.congr_hom (f.comm i j) a

theorem twice (i j k : ℕ) (a : K.X i) : K.d j k (K.d i j a) = 0 :=
  ConcreteCategory.congr_hom (K.d_comp_d i j k) a

theorem short_bijective {S T : Kronecker.Short ℂ} (g : S ⟶ T)
    (hi : ∀ a : S.X₂, S.g a = 0 → g.τ₂ a ∈ T.f.hom.range → a ∈ S.f.hom.range)
    (hs : ∀ b : T.X₂, T.g b = 0 → ∃ a : S.X₂, S.g a = 0 ∧ g.τ₂ a = b) :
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
    obtain ⟨a,ha,e⟩ := hs b.val b.2
    exact ⟨Kronecker.cls S ⟨a,ha⟩,(Kronecker.class_map _ _).trans (congrArg _ (Subtype.ext e))⟩

theorem kernel_quasi (hs : ∀ n, Function.Surjective (f.f n))
    (h₀ : ∀ x, f.f 0 x = 0 → x = 0)
    (he : ∀ (n : ℕ) x, f.f (n+1) x = 0 → K.d (n+1) (n+2) x = 0 →
      ∃ y, f.f n y = 0 ∧ K.d n (n+1) y = x) : QuasiIso f := by
  refine ⟨fun j => ?_⟩
  let i := sh.prev j
  rw [quasiIsoAt_iff' f i j (j+1) rfl (sh.next_eq' rfl)]
  apply short_bijective
  · change ∀ a, K.d j (j+1) a = 0 → f.f j a ∈ (L.d i j).hom.range → a ∈ (K.d i j).hom.range
    rintro a ha ⟨b,hb⟩
    obtain ⟨c,rfl⟩ := hs i b
    have hc : f.f j (a - K.d i j c) = 0 := by rw [map_sub,← commute,hb,sub_self]
    have hh : K.d j (j+1) (a - K.d i j c) = 0 := by rw [map_sub,ha,twice,sub_self]
    suffices hr : a - K.d i j c ∈ (K.d i j).hom.range by
      simpa only [sub_add_cancel] using (K.d i j).hom.range.add_mem hr ⟨c,rfl⟩
    cases j with
    | zero => rw [h₀ _ hc];exact Submodule.zero_mem _
    | succ j =>
      obtain ⟨v,_,hv⟩ := he j _ hc hh
      have eq : i = j := sh.prev_eq' rfl
      rw [← hv,eq]
      exact ⟨v,rfl⟩
  · change ∀ b, L.d j (j+1) b = 0 → ∃ a, K.d j (j+1) a = 0 ∧ f.f j a = b
    intro b hb
    obtain ⟨a,rfl⟩ := hs j b
    obtain ⟨c,hc,h⟩ := he j (K.d j (j+1) a) ((commute f _ _ a).symm.trans hb) (twice _ _ _ _)
    exact ⟨a - c,by rw [map_sub,h,sub_self],by rw [map_sub,hc,sub_zero]⟩

end SharpPeriods.RelativeBetti.Image
