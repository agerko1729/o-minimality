module

public import PeriodMarkedLimit.Local

@[expose] public section

/-!
# Removing actual Betti monodromy in a fixed rational stalk
-/

noncomputable section

namespace SharpPeriods.MarkedLimit

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer
open MarkedScheme
open Schemes (affine Point Character affineHomeo specMap)
open scoped Classical Schemes AffineRings Topology
set_option autoImplicit false

variable {B : Type} [CommRing B] [Algebra ℂ B] {n m : ℕ} {P : Poles B n} (M : Marks P m)
variable [Smooth (affine B).hom]
open AlgebraicBundle (Op)
open MarkedVariation (frame system G a)
open RelativeBetti.Monodromy (forms)
open Filter
open RelativeBetti.Monodromy (left punctured parameter Lifted)
open RelativeBetti.DiscMonodromy (Germ Meromorphic Near)
open MarkedDisc (Parts Data Reads limiting)
open MarkedVariation (graph mixed)
open AdmissibleBetti (NC)
variable {r : ℝ} (g : C(punctured r,Pt B))


variable {f : Data n m} (p : Parts f) (h : p.Valid r) (t : Reads (model M) g f)
variable {u v : left r} (δ : Path (ref g u) (ref g v))

abbrev log (v : left r) := NC (pair M) (loop g v)
abbrev correction (v : left r) (z : ℂ) := 1+(z/Exponential.turn) • log M g v

theorem reads (v : left r) (a : (model M).V (ref g v)) :
    log M g v (read M _ a)=read M _ (MarkedWeights.N (model M) (loop g v) a) := by
  rw [log,MarkedScheme.log,difference]

theorem map_eq (a : (model M).V (ref g u)) :
    correction M g v u.val (forms (pair M) δ (read M _ a))=
    read M _ ((1+(u.val/Exponential.turn) • MarkedWeights.N (model M) (loop g v)) ((model M).move δ a)) := by
  rw [natural]
  simp only [correction,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,reads,map_add,map_smul]

include h t
theorem untwist (l : Lifted (g.comp (parameter r)) u v δ) :
    ((upper M (ref g u)).map (forms (pair M) δ).toLinearMap).map (correction M g v u.val)=
      graph M (ref g v) (limiting p v (Complex.exp u.val)) := by
  have d := MarkedDisc.untwist (model M) g p h t δ l
  rw [MarkedWeights.logarithm] at d
  rw [MarkedVariation.graph,← d,upper]
  simp only [← Submodule.map_comp]
  congr 1
  exact LinearMap.ext (map_eq M g δ)

theorem monodromy (v : left r) (a : (model M).V (ref g v)) :
    log M g v (read M _ a)=read M _ (Exponential.turn • MarkedWeights.shear (model M) (ref g v) p.order a) := by
  rw [reads,← MarkedWeights.logarithm,MarkedDisc.monodromy (model M) g p h t v]
  rfl


end SharpPeriods.MarkedLimit
