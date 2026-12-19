module

public import PeriodThickening.Cofinal
public import PeriodFormalConnection.Intrinsic
public import Mathlib.RingTheory.Finiteness.Ideal

@[expose] public section

/-!
# Nilpotent thickenings leave the relative de Rham connection unchanged
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Thickening

open scoped BigOperators

open AlgebraicPairs Embeddings Cech

variable {K : Type} [CommRing K] {m : ℕ} {A B : Covering m K} (f : Hom A B)

/-- The arrow is contravariant. Each larger defining ideal contains
the original one, and some power lies in the original ideal. -/
structure Thick : Prop where
  onto : ∀ i, Function.Surjective (f.map i)
  nil : ∀ i, ∃ n, (B.ideal i).comap (f.map i) ^ n ≤ A.ideal i

theorem of_radical [∀ i, IsNoetherianRing (A.ring i)]
    (hf : ∀ i, Function.Surjective (f.map i))
    (hg : ∀ i, (B.ideal i).comap (f.map i) ≤ (A.ideal i).radical) : Thick f :=
  ⟨hf,fun i => Ideal.exists_pow_le_of_le_radical_of_fg (hg i) (IsNoetherian.noetherian _)⟩

namespace Thick

variable {f} (h : Thick f) (P : Generators A) (i : Index m)

abbrev post : Generators B where
  count := P.count
  project j := (f.map j).comp (P.project j)
  onto j := (h.onto j).comp (P.onto j)

theorem projection : (h.post P).projection i = (f.map i).comp (P.projection i) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [Generators.projection,AlgHom.comp_apply,MvPolynomial.aeval_X]
  exact DFunLike.congr_fun (f.comm j.1 i j.1.2) (P.project j.1 (MvPolynomial.X j.2))

theorem ideal : (h.post P).ambient.ideal i = ((B.ideal i).comap (f.map i)).comap (P.projection i) := by
  change (B.ideal i).comap ((h.post P).projection i) = _
  rw [projection]
  rfl

def envelope : Hom P.ambient (h.post P).ambient where
  map j := AlgHom.id K (P.Ring j)
  comm _ _ _ := rfl
  along j := by
    rw [h.ideal]
    exact fun _ hx => f.along j hx

theorem realizes : (h.post P).π.comp (h.envelope P) = f.comp P.π := by
  apply Hom.ext
  funext j
  exact h.projection P j

theorem power : ∃ n, (h.post P).ambient.ideal i ^ n ≤ P.ambient.ideal i := by
  obtain ⟨n,hn⟩ := h.nil i
  rw [h.ideal]
  refine ⟨n,?_⟩
  have he : ((B.ideal i).comap (f.map i)).comap (P.projection i) ^ n ≤
      ((B.ideal i).comap (f.map i) ^ n).comap (P.projection i) := by apply Ideal.le_comap_pow
  exact he.trans (Ideal.comap_mono hn)

variable [Algebra ℂ K]

theorem column (n : ℕ) : Function.Bijective ((h.envelope P).cell n i) := by
  obtain ⟨q,hq⟩ := h.power P i
  exact completed hq ((h.envelope P).along i) n

theorem columns : FormalSmooth.Columns (h.envelope P) where
  onto n j := (h.column P j n).2
  zero j x hx _ := (h.column P j 0).1 (hx.trans (map_zero _).symm)
  positive n j x hx _ := by
    have he := (h.column P j (n+1)).1 (hx.trans (map_zero _).symm)
    exact ⟨0,map_zero _,(map_zero _).trans he.symm⟩

include h in
theorem action (Q : Generators B) (k : ℕ) : Function.Bijective (P.action Q f k) := by
  let L := h.post P
  have he := (h.columns P).bijective k
  rw [P.of_lift L f _ (h.realizes P)] at he
  have hc : P.action Q f k = (L.action Q (Hom.id B) k).comp (P.action L f k) :=
    P.action_comp L Q f (Hom.id B)
  rw [hc]
  exact (L.canonical Q k).bijective.comp he

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)] (k : ℕ)

include h in
theorem bijective : Function.Bijective (Homotopy.functor f k) := h.action (generators A) (generators B) k

def equiv : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology B k :=
  LinearEquiv.ofBijective (Homotopy.functor f k) (h.bijective k)

theorem horizontal (τ : Derivation ℂ K K) (x : Homotopy.Cohomology A k) :
    (FormalConnection.gauss B k).apply τ (h.equiv k x) =
      h.equiv k ((FormalConnection.gauss A k).apply τ x) :=
  FormalConnection.natural τ k f x

end Thick

end SharpPeriods.Thickening
