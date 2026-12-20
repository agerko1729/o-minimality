module

public import PeriodRelativeBettiGeometric.Windows

@[expose] public section

/-!
# Constant algebraic zero patterns give compatible products on every chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set Topology CategoryTheory AlgebraicGeometry Strata
open scoped Classical Schemes AffineRings

variable {B W Y Z : Type} [TopologicalSpace W] [TopologicalSpace B]
  {u : W → Y} {v : W → Z} {g : B → Y} {h : B → Z} {b : B}

theorem parallel_congr {R : W → W → Prop}
    (he : ∀ x j, u x = g j ↔ v x = h j) (P : Parallel u g (g b)) (hP : P.Keeps R) :
    ∃ Q : Parallel v h (h b), Q.Keeps R := by
  let f (j) : Fiber u (g j) ≃ Fiber v (h j) := Equiv.subtypeEquivRight (fun x => he x j)
  let q : Pull v h → Pull u g := fun z => ⟨z.1,(he _ _).mpr z.2⟩
  have hf : Continuous (f b).symm := continuous_subtype_val.subtype_mk _
  let Q : Parallel v h (h b) := {
    e := fun j => ((f b).symm.trans (P.e j)).trans (f j)
    forward := P.forward.comp (continuous_fst.prodMk (hf.comp continuous_snd))
    reverse := (continuous_subtype_val.comp (P.reverse.comp (show Continuous q from
      continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  exact ⟨Q,fun j x => hP j ((f b).symm x)⟩

variable {X S : Schemes.Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [LocallyOfFiniteType S.hom] (p : X ⟶ S) (D : Schemes.Chart S) {L : Set X.left}

def GoodPattern (T : Finset D.ring) (U : Set S.left) :=
  U ⊆ D.support ∧ ∀ x y, Schemes.origin (D.map x) ∈ U → Schemes.origin (D.map y) ∈ U → Same T x y

/-- The choice of chart tests is independent of the parameter
space, homotopy and zero pattern. -/
theorem pattern (hL : IsClosed L) :
    ∃ T : Finset D.ring, ∀ U, GoodPattern D T U →
      Productive (Schemes.along p) (Schemes.origin ⁻¹' L) (Schemes.origin ⁻¹' U) := by
  obtain ⟨K⟩ := windows p D
  choose w hw using labels K.chart hL
  choose t ht using fun i => Strata.affine (K.ringMap i) (w i)
  refine ⟨Finset.univ.biUnion t,fun U hU B _ _ g hg => ?_⟩
  have hm (b) : g b ∈ range D.map := by rw [D.image];exact hU.1 (hg b)
  obtain ⟨a,ha⟩ := D.reads g g.continuous hm
  let b := Classical.choice (inferInstance : Nonempty B)
  refine assemble _ _ (Model K.chart) (maps K.chart) _ b (fun i => (K.chart i).embedding) ?_ ?_
  · rintro x ⟨j,hj⟩
    exact K.covers x (hj ▸ hm j)
  intro i
  have H : Mobile (fun x : Pt (K.chart i).ring => x.comp (K.ringMap i)) (Same (w i))
      ((Schemes.origin ∘ D.map) ⁻¹' U) := fun C _ η hη he =>
    ht i C η hη fun x y => (hU.2 _ _ (he x) (he y)).mono (Finset.subset_biUnion_of_mem _ (Finset.mem_univ i))
  obtain ⟨P,hP⟩ := H.parallel a (fun j => show Schemes.origin (D.map (a j)) ∈ U by rw [ha];exact hg j) b
  refine parallel_congr ?_ P (fun j x => hw i _ _ (hP j x))
  intro x j
  change Pt (K.chart i).ring at x
  change x.comp (K.ringMap i) = a j ↔ Schemes.along p ((K.chart i).map x) = g j
  rw [K.commutes,← ha,D.embedding.injective.eq_iff]

end SharpPeriods.RelativeBetti.Geometric
