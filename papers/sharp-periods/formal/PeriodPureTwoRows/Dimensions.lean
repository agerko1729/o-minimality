module

public import PeriodPureTwoRows.Counts

@[expose] public section

/-! # Dimension formulas in two-chart coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwoRows
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule
variable {U V W Z : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module ℂ U] [Module ℂ V] [Module ℂ W] [Module ℂ Z]

structure Size (X : Type) [AddCommGroup X] [Module ℂ X] (d : ℕ) : Prop where
  finite : FiniteDimensional ℂ X
  rank : Module.finrank ℂ X = d

theorem Size.transfer {d : ℕ} (h : Size V d) (e : U ≃ₗ[ℂ] V) : Size U d := by
  have := h.finite
  exact ⟨e.symm.finiteDimensional,e.finrank_eq.trans h.rank⟩

theorem Size.prod {m n : ℕ} (h : Size U m) (g : Size V n) : Size (U × V) (m+n) := by
  have := h.finite
  have := g.finite
  exact ⟨inferInstance,by rw [Module.finrank_prod,h.rank,g.rank]⟩

theorem Size.coordinates (d : ℕ) : Size (Fin d → ℂ) d :=
  ⟨inferInstance,Module.finrank_fin_fun _⟩

structure Dimensions (f : U →ₗ[ℂ] V) (a b : ℕ) : Prop where
  sections : Size f.ker a
  obstruction : Size (V ⧸ f.range) b

theorem twist (s : ℤ) : Dimensions (PureCurve.delta s) (s+1).toNat (-1-s).toNat :=
  ⟨(Size.coordinates _).transfer (PureCurve.kernel s).symm,
   (Size.coordinates _).transfer (PureCurve.cokernel s)⟩


variable {K : Type} [CommRing K] [Algebra ℂ K] {A : Covering 2 K}
  [∀i,Algebra ℂ (A.ring i)] [∀i,IsScalarTower ℂ K (A.ring i)] (n : ℕ)



theorem compute {g : ℕ} {f : U →ₗ[ℂ] V} {t : W →ₗ[ℂ] Z}
    (H : Curve A) (E : Model A 0 f) (L : Model A 1 t)
    (e : Dimensions f 1 g) (l : Dimensions t g 1) : Table (S A) g := by
  have a := e.sections.transfer E.sections
  have b := e.obstruction.transfer E.obstruction
  have c := l.sections.transfer L.sections
  have d := l.obstruction.transfer L.obstruction
  have z (k n) : 1<n ∨ (k ≠ n ∧ k ≠ n+1) → RowExact (S A) k n := by
    rintro (h | ⟨u,v⟩)
    · exact beyond A H k n h
    exact sparse A E.absolute u v
  refine ⟨?_,a.rank,b.rank,c.rank,d.rank,z⟩
  intro k n
  by_cases h : 1<n ∨ (k ≠ n ∧ k ≠ n+1)
  · have := (vanishing ..).mp (z k n h)
    infer_instance
  rcases show n = 0 ∨ n = 1 by omega with rfl | rfl
  · rcases show k=0 ∨ k=1 by omega with rfl | rfl
    · exact a.finite
    exact b.finite
  rcases show k=1 ∨ k=2 by omega with rfl | rfl
  · exact c.finite
  exact d.finite

end SharpPeriods.PureTwoRows
