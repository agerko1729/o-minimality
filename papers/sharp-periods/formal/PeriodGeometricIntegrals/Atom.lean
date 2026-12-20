module

public import PeriodGeometricIntegrals.Project

@[expose] public section

/-!
# The analytic density on each simplex computes the specialized algebraic form
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

open Cycles Cycles.Chains
variable {x : Pt K} {D : Rings ℂ G} (g : AlgebraicBundleBase.Morphism x B D.abs)
  (F : D.Presentation) (i : G.Node) (n : ℕ)

open AlgebraicBundleStokes MeasureTheory Hartshorne DeRham
variable (w : B.rel.Z) (σ : AlgebraicBundleCompare.simplex (F i) univ n)

theorem read_form :
    ((realization B S E).forms (code B w)).ambient.cochain (S.store x) n i
      (atom (((project B S E g).map i).comp σ.val)) =
      AlgebraicBundleCompare.read (F i) univ n ((g.lift i).pull n (w.val i n)) σ := by
  let L := realization B S E
  let p := ((project B S E g).map i).comp σ.val
  let t := S.store x
  let f := (layout B S E).coords.place t i
  let u := ((realization B S E).forms (code B w)).ambient.field t n i
  change Chains.extend (fun ρ : Simp (((layout B S E).bundle.fiber (S.store x)).X i) n => Cycles.Chains.integrate (f.comp ρ) u) (atom p) = _
  rw [extend_atom]
  obtain ⟨_,hs⟩ := project_tame B S E (D := D.abs) g F i n σ
  obtain ⟨_,ht⟩ := σ.prop.2
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Cycles.analytic_ae hs),ae_restrict_of_ae (Cycles.analytic_ae ht),
    ae_restrict_mem (Cycles.compact_simplex n).isClosed.measurableSet] with z hz hy he
  let a := Diagram.Charted.test (layout B S E).coords t (sample p) z (hz he)
  let b : Intrinsic.Test ((AlgebraicBundleSheet.frame (F i)).map '' univ) n :=
    ⟨sample ((AlgebraicBundleSheet.frame (F i)).map.comp σ.val),z,hy he,Eventually.of_forall fun _ => ⟨_,mem_univ _,rfl⟩⟩
  have e : L.sample (mem_univ t) a (Cycles.frame n) =
      (g.lift i).sample ((readAlg (F i) univ).sample b (Cycles.frame n)) := by
    apply RelativeBase.read_sample (readAlg (F i) univ) b _ (L.reads t (mem_univ _) i) a _ rfl
    intro c
    apply Eventually.of_forall
    intro y
    let h := σ.val (asDelta y)
    refine ((layout B S E).value_at i c t _).trans ?_
    exact ((E i).value_store c (h.comp (g.map i))).trans ((F i).value_store ((g.map i) c) h).symm
  refine (L.read_density (mem_univ t) (represents B w) (sample p) z (hz he)).trans ?_
  have hv : Adic.Lifts ((algebras B).ideal i) 1 (forms B w.val n i) (w.val i n) := Adic.of _ _ _
  refine ((L.sample (mem_univ t) a (Cycles.frame n)).compute _ le_rfl hv).trans ?_
  rw [e]
  exact ((g.lift i).read_pull _ (w.val i n)).symm.trans ((Integral.good _ _).value b).symm

end SharpPeriods.GeometricIntegrals
