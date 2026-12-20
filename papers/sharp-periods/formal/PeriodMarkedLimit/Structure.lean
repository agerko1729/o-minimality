module

public import PeriodMarkedLimit.Untwist

@[expose] public section

/-!
# The limiting mixed Hodge structure on the actual integral fiber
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

def limit (v : left r) := mixed M (ref g v) (limiting p v 0)

theorem relative (v : left r) :
    RelativeMonodromy.Relative (log M g v) (W M (ref g v)) MarkedWeights.centers (limit M g p v).W :=
  ((MarkedScheme.result M).complex (loop g v) _).mpr (funext (MarkedVariation.weights _ _ _))

theorem lowers (v : left r) (k : ℤ) :
    MapsTo (log M g v) ((limit M g p v).F k) ((limit M g p v).F (k-1)) := by
  let U := graph M (ref g v) (limiting p v 0)
  change MapsTo (log M g v) (DeligneTate.flag U k) (DeligneTate.flag U (k-1))
  by_cases e : k≤1
  · rw [show DeligneTate.flag U (k-1)=⊤ from ite_eq_left (by omega)]
    exact fun _ _ => Submodule.mem_top
  have a : DeligneTate.flag U k=⊥ := by
    rw [DeligneTate.flag,ite_eq_right (show ¬k≤0 by omega),ite_eq_right (show k≠1 by omega)]
  rw [a]
  rintro _ rfl
  rw [map_zero]
  exact Submodule.zero_mem _

include h t
theorem transport (l : Lifted (g.comp (parameter r)) u v δ) (z : ℂ) :
    (graph M (ref g u) (limiting p u z)).map (forms (pair M) δ).toLinearMap=
      graph M (ref g v) (limiting p v z) := by
  have a : (model M).period δ+limiting p u z=limiting p v z := by
    rw [MarkedDisc.path (model M) g p h t l,limiting,limiting]
    abel
  rw [MarkedVariation.graph,MarkedVariation.graph,← a,← MarkedWeights.image,← Submodule.map_comp,← Submodule.map_comp]
  exact congrArg (fun k => Submodule.map k _) (LinearMap.ext (natural M δ))

theorem canonical (v : left r) {f' : Data n m} (a : Parts f') (q : a.Valid r) (e : Reads (model M) g f') :
    limit M g p v=limit M g a v :=
  congrArg (mixed M (ref g v)) (MarkedDisc.agrees (model M) g p h t a q e v).self_of_nhds


end SharpPeriods.MarkedLimit
