module

public import PeriodAlgebraicBundleBase
public import PeriodPureForms.Filtration

@[expose] public section

/-! # Integration and pullback of the ordinary form filtration on Betti cohomology -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureForms
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleRelative
attribute [local instance] AlgebraicBundleRelative.scalar
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
variable (S : Rings K G) (E : S.Presentation) (k : ℕ)
/-- Image under the actual integration pairing, with absolute
forms on the total diagram. -/
def betti (p : ℤ) : Submodule ℂ (Module.Dual ℂ (S.space.Betti k)) :=
  (F S.abs k p).map (S.pair E k)

theorem descending : Antitone (betti S E k) :=
  fun _ _ h => Submodule.map_mono ((filtration S.abs).mono k h)

theorem betti_bot {p : ℤ} (h : (k : ℤ) < p) : betti S E k p = ⊥ := by
  rw [betti,separated _ _ h,Submodule.map_bot]

theorem betti_top [∀i,Algebra.Smooth ℂ (S.R i)] {p : ℤ} (h : p ≤ 0) : betti S E k p = ⊤ := by
  rw [betti,exhaustive _ _ h,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (S.perfect E k).2

theorem detects [∀ i,Algebra.Smooth ℂ (S.R i)] (p x) :
    S.pair E k x ∈ betti S E k p ↔ x ∈ F S.abs k p := by
  constructor
  · rintro ⟨v,hv,e⟩
    rw [← (S.perfect E k).1 e]; exact hv
  exact fun h => ⟨x,h,rfl⟩

variable {L : Type} [CommRing L] [Algebra ℂ L] {t : K →ₐ[ℂ] L} {U : Rings L G}
  (f : AlgebraicBundleBase.Morphism t S U) (D : U.Presentation)

theorem abs_grade : S.abs.grade.Preserves U.abs.grade f.abs.total :=
  Partition.preserves _ _ _ fun i k v => (Series.diagonal (V := DeRham.Omega ℂ (S.R i))
    (W := DeRham.Omega ℂ (U.R i)) (morph (f.map i)).f
    (fun _ _ n e => congrArg (DeRham.pull (f.map i) n) e) (G.level i) k v).symm

theorem abs_respects : (filtration S.abs).Respects (filtration U.abs) f.abs.total := by
  intro p v hv i n h
  change DeRham.pull (f.map i) n (v i n) = 0
  rw [hv i n h,map_zero]

theorem betti_natural (p) :
    ∀ x ∈ betti S E k p, (f.points.betti k).dualMap x ∈ betti U D k p := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(abs_grade S f).map k x,(filtration S.abs).respects (abs_grade S f) (abs_respects S f) k p hx,?_⟩
  exact LinearMap.ext (f.natural E D k x.val)

def identity : AlgebraicBundleBase.Morphism (AlgHom.id ℂ K) S S :=
  ⟨fun i => AlgHom.id ℂ (S.R i),fun _ _ => rfl,fun _ _ _ _ => rfl⟩

theorem on_forms (x) : (identity S).abs.total.h x = x := by
  obtain ⟨z,rfl⟩ := S.absolute.onto x
  refine congrArg S.absolute.cls (Subtype.ext ?_)
  funext i n
  exact DeRham.pull_id n _

theorem on_betti (b) : (identity S).points.betti k b = b := by
  obtain ⟨w,rfl⟩ := Evaluation.onto S.space k b
  refine congrArg (S.space.classOf k) (Subtype.ext ?_)
  funext n i
  exact @Cycles.Chains.mapping_id _ (S.space.X i).str n _

theorem independent (D' : S.Presentation) : S.pair E k = S.pair D' k ∧ betti S E k = betti S D' k := by
  have e : S.pair E k = S.pair D' k := by
    apply LinearMap.ext; intro x
    apply LinearMap.ext; intro b
    have h := (identity S).natural D' E k x.val b
    rw [on_forms, on_betti] at h
    exact h
  exact ⟨e,funext fun p => by rw [betti,betti,e]⟩

end SharpPeriods.PureForms
