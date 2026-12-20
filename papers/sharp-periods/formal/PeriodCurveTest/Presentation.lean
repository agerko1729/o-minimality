module

public import PeriodCurveTest.Trait
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

/-!
# Specializing constants in a finite presentation without changing the matrix one-form
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open MvPolynomial
open scoped Classical

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

theorem finite_coefficients {I : Type} (p : MvPolynomial I k) :
    ∃ s : Finset k, ∀ (L : Type) [CommRing L] (f g : MvPolynomial I k →+* L),
      (∀ c ∈ s, f (C c) = g (C c)) → (∀ i, f (X i) = g (X i)) → f p = g p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨{c},fun _ _ _ _ h _ => h c (Finset.mem_singleton_self c)⟩
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s ∪ t,fun L _ f g h w => ?_⟩
    rw [map_add,map_add,hs L f g (fun x hx => h x (Finset.mem_union_left t hx)) w,
      ht L f g (fun x hx => h x (Finset.mem_union_right s hx)) w]
  | mul_X p i hp =>
    obtain ⟨s,hs⟩ := hp
    exact ⟨s,fun L _ f g h w => by rw [map_mul,map_mul,hs L f g h w,w]⟩

/-- A ring map compatible with the scalar embedding on a finite
set of coefficients can be replaced by an algebra map with the
same values on any prescribed finite set of elements. -/
theorem presentation [Algebra.FiniteType k A] (s : Finset A) :
    ∃ t : Finset k, ∀ (L : Type) [CommRing L] [Algebra k L] (f : A →+* L),
      (∀ c ∈ t, f (algebraMap k A c) = algebraMap k L c) → ∃ g : A →ₐ[k] L, ∀ x ∈ s, g x = f x := by
  obtain ⟨I,π,hπ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp (inferInstance : Algebra.FiniteType k A)
  obtain ⟨b,hb⟩ := IsNoetherian.noetherian (RingHom.ker π.toRingHom)
  choose z hz using hπ
  let u := b ∪ s.image z
  choose c hc using fun p : MvPolynomial I k => finite_coefficients p
  refine ⟨u.biUnion c,fun L _ _ f h => ?_⟩
  let v : MvPolynomial I k →ₐ[k] L := aeval (fun i => f (π (X i)))
  have he (p) (hp : p ∈ u) : f (π p) = v p := by
    apply hc p L (f.comp π.toRingHom) v.toRingHom
    · intro x hx
      change f (π (algebraMap k _ x)) = v (algebraMap k _ x)
      rw [π.commutes,v.commutes,h x (Finset.mem_biUnion.mpr ⟨p,hp,hx⟩)]
    · intro i
      change f (π (X i)) = v (X i)
      rw [show v = aeval (fun j => f (π (X j))) from rfl,aeval_X]
  have hw : RingHom.ker π.toRingHom ≤ RingHom.ker v.toRingHom := by
    rw [← hb,Submodule.span_le]
    intro p hp
    have hy : π p = 0 := (show p ∈ RingHom.ker π.toRingHom from hb ▸ Submodule.subset_span hp)
    change v p = 0
    rw [← he p (Finset.mem_union_left _ hp),hy,map_zero]
  have hs : Function.Surjective π := fun x => ⟨z x,hz x⟩
  refine ⟨π.liftOfSurjective hs v hw,fun x hx => ?_⟩
  rw [← hz x,AlgHom.liftOfSurjective_apply]
  exact (he _ (Finset.mem_union_right b (Finset.mem_image_of_mem z hx))).symm

variable {n r : ℕ} (u : Fin n → A) (Y : Fin n → Matrix (Fin r) (Fin r) A)

def entries : Finset A := Finset.univ.image u ∪
  Finset.univ.image (fun x : Fin n × Fin r × Fin r => Y x.1 x.2.1 x.2.2)

/-- The test only uses the coordinates and the coefficients of the
one-form. The algebra map can vary separately on each sheet. -/
theorem Test.specialize {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {u : Fin n → A} {Y : Fin n → Matrix (Fin r) (Fin r) A} (h : Test u Y) :
    ∃ t : Finset ℂ, ∀ (R L : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
      [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
      (T : Trait ℂ R L) (f : A →+* L),
      (∀ c ∈ t, f (algebraMap ℂ A c) = algebraMap ℂ L c) → Nearby.Regular (T.pull u Y f) := by
  obtain ⟨t,ht⟩ := presentation (k := ℂ) (entries u Y)
  refine ⟨t,fun R L _ _ _ _ _ _ _ _ _ T f hf => ?_⟩
  obtain ⟨g,hg⟩ := ht L f hf
  have hu (i) : g (u i) = f (u i) := hg _ (Finset.mem_union_left _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))
  have hy (i a b) : g (Y i a b) = f (Y i a b) :=
    hg _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,a,b),Finset.mem_univ _,rfl⟩))
  have he : T.matrix u Y g.toRingHom = T.matrix u Y f := by
    ext a b
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (congrArg T.diff.op (hu i)) (hy i a b)
  rw [Trait.pull,← he]
  exact h R L T g

end SharpPeriods.CurveTest
