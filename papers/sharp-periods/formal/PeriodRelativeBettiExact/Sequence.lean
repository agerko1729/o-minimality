module

public import PeriodRelativeBettiExact.Row

@[expose] public section

/-!
# The long exact sequence of relative singular cohomology with the connecting homomorphism
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

structure Degree where
  tag : Tag
  k : ℕ

def initial : Degree := ⟨.rel,0⟩

def Degree.next : Degree → Degree
  | ⟨.rel,k⟩ => ⟨.whole,k⟩
  | ⟨.whole,k⟩ => ⟨.part,k⟩
  | ⟨.part,k⟩ => ⟨.rel,k+1⟩

namespace Row

variable (A : Row) (K : Type) [CommRing K]

abbrev term (j : Degree) := cohom K (A.space j.tag) j.k

/-- The three maps in order. The sign of the connecting map is Mathlib's
snake-lemma sign for the short exact sequence of cochain complexes. -/
def arrow : ∀ j : Degree, A.term K j ⟶ A.term K j.next
  | ⟨.rel,k⟩ => homologyMap ((cochainFunctor K).map A.first.op) k
  | ⟨.whole,k⟩ => homologyMap ((cochainFunctor K).map A.second.op) k
  | ⟨.part,k⟩ => (A.shortExact K).δ k (k+1) rfl

theorem injective : Function.Injective (A.arrow K initial) :=
  (ModuleCat.mono_iff_injective _).mp (start _ (A.shortExact K))

theorem consecutive (j : Degree) : Function.Exact (A.arrow K j) (A.arrow K j.next) := by
  obtain ⟨i,k⟩ := j
  cases i with
  | rel => exact exact_values ((A.shortExact K).homology_exact₂ k)
  | whole => exact exact_values ((A.shortExact K).homology_exact₃ k (k+1) rfl)
  | part => exact exact_values ((A.shortExact K).homology_exact₁ k (k+1) rfl)

variable (B : Row)

structure Map where
  a : ∀ i, A.space i ⟶ B.space i
  fst : A.first ≫ a .rel = a .whole ≫ B.first
  snd : A.second ≫ a .whole = a .part ≫ B.second

namespace Map

variable {A B} (v : A.Map B)

def arrow (j : Degree) : B.term K j ⟶ A.term K j :=
  homologyMap ((cochainFunctor K).map (v.a j.tag).op) j.k

def cochains : B.cochain K ⟶ A.cochain K where
  τ₁ := (cochainFunctor K).map (v.a .rel).op
  τ₂ := (cochainFunctor K).map (v.a .whole).op
  τ₃ := (cochainFunctor K).map (v.a .part).op
  comm₁₂ := by
    change (cochainFunctor K).map (v.a .rel).op ≫ (cochainFunctor K).map A.first.op =
      (cochainFunctor K).map B.first.op ≫ (cochainFunctor K).map (v.a .whole).op
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,v.fst]
  comm₂₃ := by
    change (cochainFunctor K).map (v.a .whole).op ≫ (cochainFunctor K).map A.second.op =
      (cochainFunctor K).map B.second.op ≫ (cochainFunctor K).map (v.a .part).op
    rw [← Functor.map_comp,← Functor.map_comp,← op_comp,← op_comp,v.snd]

theorem natural (j : Degree) : v.arrow K j ≫ A.arrow K j = B.arrow K j ≫ v.arrow K j.next := by
  obtain ⟨i,k⟩ := j
  cases i with
  | rel => exact ((homologyFunctor _ _ k).mapShortComplex.map (v.cochains K)).comm₁₂
  | whole => exact ((homologyFunctor _ _ k).mapShortComplex.map (v.cochains K)).comm₂₃
  | part => exact (HomologySequence.δ_naturality (v.cochains K) (B.shortExact K) (A.shortExact K) k (k+1) rfl).symm

end Map
end Row

end SharpPeriods.RelativeBetti.LongExact
