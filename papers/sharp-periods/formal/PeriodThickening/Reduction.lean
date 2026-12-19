module

public import PeriodThickening.Comparison

@[expose] public section

/-!
# Pairings, connections and morphisms descend to the reduced pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Thickening

open scoped BigOperators

open AlgebraicPairs Embeddings Cech AffineRings

open scoped Classical

variable {K : Type} [CommRing K] {m : ℕ} {A B : Covering m K} {f : Hom A B}

section Evaluation

variable [Algebra ℂ K] [∀ i, Algebra ℂ (A.ring i)] [∀ i, IsScalarTower ℂ K (A.ring i)]
  [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)] (h : Thick f)

include h in
theorem Thick.identical : f.Identical := by
  intro i
  let L := (f.map i).restrictScalars ℂ
  obtain ⟨n,hn⟩ := h.nil i
  have he : V ((B.ideal i).comap L) = V (A.ideal i) := by
    ext x
    constructor
    · exact fun hx a ha => hx (f.along i ha)
    · intro hx a ha
      change x a = 0
      by_contra e
      apply pow_ne_zero n e
      rw [← map_pow]
      exact hx (hn (Ideal.pow_mem_pow ha n))
  exact ⟨(onLocus L (h.onto i) (B.ideal i)).trans (Homeomorph.setCongr he),fun _ => rfl⟩

variable [∀ i, Algebra.FiniteType K (A.ring i)] [∀ i, Algebra.FiniteType K (B.ring i)]
    [Nontrivial K] [Algebra.FiniteType ℂ K] {E : Layout A.cochains} (R : Frames B)
    {X : Type} [TopologicalSpace X] {D : Cycles.Transport.Bundle E.base.Ambient X}
    {U : Set E.base.Ambient} {F : Family D U m} (H : A.Atlas E F) {k : ℕ}

theorem Thick.pairing (z : Homotopy.Cohomology A k) :
    Homotopy.pairing (h.identical.change R H) (h.equiv k z) = Homotopy.pairing H z :=
  Homotopy.natural H _ f (fun _ _ => rfl) z

end Evaluation

section Reduction

variable (A)

/-- Replace the ideals by their radicals, retaining the embedding
and every incidence map. -/
abbrev radical : Covering m K := { A with
  ideal i := (A.ideal i).radical
  along i j e x hx := by
    obtain ⟨n,hn⟩ := hx
    refine ⟨n,?_⟩
    rw [← map_pow]
    exact A.along i j e hn }

def erase : Hom A (radical A) := ⟨fun _ => AlgHom.id _ _,fun _ _ _ => rfl,fun _ => Ideal.le_radical⟩

abbrev reduced := (radical A).singular

def reduce : Hom A (reduced A) := (radical A).quotient.comp (erase A)

theorem reduce_ideal (i : Index m) :
    ((reduced A).ideal i).comap ((reduce A).map i) = (A.ideal i).radical :=
  ((radical A).closed_quotient i).2.symm

variable [IsNoetherianRing K] [∀ i, Algebra.FiniteType K (A.ring i)]

theorem thick : Thick (reduce A) := by
  have (i : Index m) : IsNoetherianRing (A.ring i) := Algebra.FiniteType.isNoetherianRing K _
  exact of_radical _ (fun i => ((radical A).closed_quotient i).1) (fun i => (reduce_ideal A i).le)

variable [Algebra ℂ K] (k : ℕ)

def reduction : Homotopy.Cohomology A k ≃ₗ[K] Homotopy.Cohomology (reduced A) k := (thick A).equiv k

theorem horizontal (τ : Derivation ℂ K K) (x : Homotopy.Cohomology A k) :
    (FormalConnection.gauss (reduced A) k).apply τ (reduction A k x) =
      reduction A k ((FormalConnection.gauss A k).apply τ x) :=
  (thick A).horizontal k τ x

variable {A} [∀ i, Algebra.FiniteType K (B.ring i)]

/-- Agreement on the reduced targets suffices for equality on all
algebraic de Rham classes. -/
theorem congruent (f g : Hom A B) (h : ∀ i x, f.map i x - g.map i x ∈ (B.ideal i).radical) :
    Homotopy.functor f k = Homotopy.functor g k := by
  have he : ((reduce B).comp f).Agrees ((reduce B).comp g) := by
    intro i x
    change (reduce B).map i (f.map i x) - (reduce B).map i (g.map i x) ∈ (reduced B).ideal i
    rw [← map_sub]
    exact (reduce_ideal B i).ge (h i x)
  have ht := Homotopy.congruent_maps _ _ (k := k) he
  rw [Homotopy.comp,Homotopy.comp] at ht
  exact LinearMap.ext fun x => (reduction B k).injective (LinearMap.congr_fun ht x)

end Reduction

end SharpPeriods.Thickening
