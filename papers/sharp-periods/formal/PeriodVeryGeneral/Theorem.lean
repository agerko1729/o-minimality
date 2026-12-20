module

public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import PeriodSpecializationDixmier.Spectrum

@[expose] public section

/-!
# Uniform vanishing for countably many tests on a closed locus
-/

namespace SharpPeriods.VeryGeneral

open Set Function Filter

set_option autoImplicit false

noncomputable section

/-!
## Countable generating families over a field
-/

section gCount

open scoped Classical
open SpecializationDixmier
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

theorem span {s : Set M} (hs : s.Countable) (h : Submodule.span K s = ⊤) : Covered K M := by
  let _ := hs.toEncodable
  let f : ℕ → M := fun n => ((Encodable.decode n : Option s).map Subtype.val).getD 0
  let V (n) := Submodule.span K (f '' Iic n)
  have hm : Monotone V := fun _ _ h => Submodule.span_mono (image_mono (Iic_subset_Iic.mpr h))
  have hf (n) : Module.Finite K (V n) := Module.Finite.span_of_finite _ ((finite_Iic _).image _)
  refine ⟨⟨V,hm,hf⟩,fun x => ?_⟩
  have hx : x ∈ Submodule.span K s := h.symm ▸ Submodule.mem_top
  change ∃ n, x ∈ V n
  induction hx using Submodule.span_induction with
  | mem x hx =>
    let y : s := ⟨x,hx⟩
    refine ⟨Encodable.encode y,Submodule.subset_span ⟨Encodable.encode y,mem_Iic.mpr le_rfl,?_⟩⟩
    simp only [f,Encodable.encodek,Option.map_some,Option.getD_some];rfl
  | zero => exact ⟨0,(V _).zero_mem⟩
  | add x y _ _ h g =>
    obtain ⟨n,hn⟩ := h
    obtain ⟨m,hg⟩ := g
    exact ⟨max n m,(V _).add_mem (hm (le_max_left ..) hn) (hm (le_max_right ..) hg)⟩
  | smul c x _ h =>
    obtain ⟨n,hn⟩ := h
    exact ⟨n,(V _).smul_mem c hn⟩

theorem products {A : Type} [Monoid A] {s : Set A} (hs : s.Countable) : (Submonoid.closure s : Set A).Countable := by
  have := hs.to_subtype
  let f := fun l : List s => (l.map Subtype.val).prod
  apply (countable_range f).mono
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem x hx => exact ⟨[⟨x,hx⟩],by simp [f]⟩
  | one => exact ⟨[],rfl⟩
  | mul a b _ _ h g =>
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,rfl⟩ := g
    exact ⟨u++v,by simp [f]⟩

theorem adjoin {A : Type} [CommRing A] [Algebra K A] {s : Set A} (hs : s.Countable)
    (h : Algebra.adjoin K s = ⊤) : Covered K A := by
  apply span (products hs)
  rw [← Algebra.adjoin_eq_span,h,Algebra.top_toSubmodule]

end gCount

/-!
## The Nullstellensatz for countably generated algebras
-/

section gField

open scoped Classical
open SpecializationDixmier
variable {K A : Type} [Field K] [IsAlgClosed K] [Uncountable K]

theorem scalar [Field A] [Algebra K A] (h : Covered K A) : Surjective (algebraMap K A) := by
  intro a
  let E := LinearMap.mulLeft K a
  obtain ⟨c,hc⟩ := spectrum h E
  refine ⟨c,?_⟩
  by_contra! hn
  have he (x : A) : difference E c x = (a - algebraMap K A c)*x := by
    rw [value,Algebra.smul_def,sub_mul];rfl
  have hz := sub_ne_zero.mpr hn.symm
  exact hc ⟨fun x y hxy => mul_left_cancel₀ hz (by rwa [he,he] at hxy),
    fun x => ⟨(a-algebraMap K A c)⁻¹*x,by rw [he,← mul_assoc,mul_inv_cancel₀ hz,one_mul]⟩⟩

theorem point [CommRing A] [Nontrivial A] [Algebra K A] (h : Covered K A) : Nonempty (A →ₐ[K] K) := by
  obtain ⟨J,hJ⟩ := Ideal.exists_maximal A
  have := hJ
  let L := A ⧸ J
  let _ : Field L := Ideal.Quotient.field J
  let f := Ideal.Quotient.mkₐ K J
  have he : Covered K L := by
    obtain ⟨V,hV⟩ := h
    exact ⟨_,hV.push f.toLinearMap Ideal.Quotient.mk_surjective⟩
  let g := AlgEquiv.ofBijective (Algebra.ofId K L) ⟨(algebraMap K L).injective,scalar he⟩
  exact ⟨g.symm.toAlgHom.comp f⟩

end gField

/-!
## Avoiding countably many proper equations on an irreducible affine variety
-/

section gAvoid

open scoped Classical
open SpecializationDixmier
variable {K A : Type} [Field K] [IsAlgClosed K] [Uncountable K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

theorem avoid [IsDomain A] (s : Set A) (h : s.Countable) (hs : 0 ∉ s) :
    ∃ f : A →ₐ[K] K, ∀ x ∈ s, f x ≠ 0 := by
  let L := FractionRing A
  let g := IsScalarTower.toAlgHom K A L
  obtain ⟨u,hu⟩ := Algebra.FiniteType.out (R := K) (A := A)
  let v := g '' (u : Set A) ∪ (fun x => (g x)⁻¹) '' s
  have hv : v.Countable := ((u.finite_toSet.image g).countable).union (h.image _)
  let B := Algebra.adjoin K v
  have he : (⊤ : Subalgebra K A) ≤ B.comap g := by
    rw [← hu,Algebra.adjoin_le_iff]
    exact fun x hx => Algebra.subset_adjoin (.inl ⟨x,hx,rfl⟩)
  let a := g.codRestrict B (fun x => he (by trivial))
  have hB : Covered K B := adjoin (hv.preimage Subtype.val_injective) Algebra.adjoin_adjoin_coe_preimage
  obtain ⟨b⟩ := point hB
  refine ⟨b.comp a,fun x hx => ?_⟩
  have hn : g x ≠ 0 := IsFractionRing.to_map_eq_zero_iff.not.mpr (fun he => hs (he ▸ hx))
  let y : B := ⟨(g x)⁻¹,Algebra.subset_adjoin (.inr ⟨x,hx,rfl⟩)⟩
  have hy : a x * y = 1 := Subtype.ext (mul_inv_cancel₀ hn)
  exact (IsUnit.of_mul_eq_one y hy).map b |>.ne_zero

theorem prime (I : Ideal A) [I.IsPrime] (s : Set A) (hs : s.Countable) :
    ∃ f : A →ₐ[K] K, I ≤ RingHom.ker f ∧ ∀ x ∈ s, f x = 0 → x ∈ I := by
  let g := Ideal.Quotient.mkₐ K I
  let u := g '' (s \ (I : Set A))
  have hu : u.Countable := (hs.mono sdiff_subset).image _
  have hz : 0 ∉ u := by
    rintro ⟨x,⟨_,hx⟩,he⟩
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mp he)
  obtain ⟨b,hb⟩ := avoid (K := K) u hu hz
  refine ⟨b.comp g,?_,fun x hx he => by_contra fun hn => hb _ ⟨x,⟨hx,hn⟩,rfl⟩ he⟩
  intro x hx
  change b (g x) = 0
  rw [show g x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]

end gAvoid

/-!
## Uniform vanishing for countably many tests on a closed locus
-/

section gDetect

open scoped Classical
variable {K A : Type} [Field K] [IsAlgClosed K] [Uncountable K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

theorem detect (I : Ideal A) {s : Set A} (hs : s.Countable) :
    ∃ v : Finset (A →ₐ[K] K), (∀ f ∈ v, I ≤ RingHom.ker f) ∧
      ∀ x ∈ s, (∀ f ∈ v, f x = 0) → x ∈ I.radical := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let _ := (Ideal.finite_minimalPrimes_of_isNoetherianRing A I).fintype
  have he (p : I.minimalPrimes) :
      ∃ f : A →ₐ[K] K, I ≤ RingHom.ker f ∧ ∀ x ∈ s, f x = 0 → x ∈ p.val := by
    have := p.prop.1.1
    obtain ⟨f,hf,h⟩ := prime (K := K) p.val s hs
    exact ⟨f,p.prop.1.2.trans hf,h⟩
  choose f hf h using he
  refine ⟨Finset.univ.image f,?_,fun x hx he => ?_⟩
  · intro g hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact hf i
  rw [← Ideal.sInf_minimalPrimes,Ideal.mem_sInf]
  exact fun p hp => h ⟨p,hp⟩ x hx (he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem uniform (I : Ideal A) (u : ℕ → Set A) (hc : ∀ k, (u k).Countable)
    (h : ∀ f : A →ₐ[K] K, I ≤ RingHom.ker f → ∀ᶠ k : ℕ in atTop, ∀ x ∈ u k, f x = 0) :
    ∀ᶠ k : ℕ in atTop, u k ⊆ I.radical := by
  obtain ⟨v,hv,he⟩ := detect (K := K) I (countable_iUnion hc)
  filter_upwards [eventually_all.mpr (fun i : v => h i.val (hv i.val i.prop))] with k hk x hx
  exact he x (mem_iUnion_of_mem k hx) fun f hf => hk ⟨f,hf⟩ x hx

def Claims : Prop :=
  ∀ (K A : Type) [Field K] [IsAlgClosed K] [Uncountable K] [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (I : Ideal A) (u : ℕ → Set A), (∀ k, (u k).Countable) →
    (∀ f : A →ₐ[K] K, I ≤ RingHom.ker f → ∀ᶠ k : ℕ in atTop, ∀ x ∈ u k, f x = 0) →
    ∀ᶠ k : ℕ in atTop, u k ⊆ I.radical

theorem verified : Claims := @uniform

end gDetect

end
end SharpPeriods.VeryGeneral
