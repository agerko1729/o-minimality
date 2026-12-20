module

public import PeriodMarkedAdmissibility.Theorem

@[expose] public section

/-!
# Laurent factorizations of every ratio on a meromorphic disc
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



def inclusion {s : ℝ} (h : s≤r) : C(punctured s,punctured r) where
  toFun z := ⟨z.val,z.2.1,z.2.2.trans_le (Real.exp_le_exp.mpr h)⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem expansion (h : RelativeBetti.DiscMonodromy.Meromorphic g) :
    ∃ (f : Data n m) (p : Parts f),∀ᶠ s in atBot,∃ e : s≤r,
      p.Valid s ∧ Reads (model M) (g.comp (inclusion e)) f := by
  let D := (PerversePeriods.canonical (pair M) 0).image
  let A := MarkedAdmissibility.basis M
  obtain ⟨C,G,hG⟩ := BoundaryMixed.chart D h
  let p := A.parts D C G
  refine ⟨A.values D C G,p,?_⟩
  filter_upwards [eventually_le_atBot r,p.valid,MarkedDisc.small hG] with s hs hp hg
  refine ⟨hs,hp,fun z i j => ?_⟩
  exact (congrArg ((model M).ratio i j) (hg z ((inclusion hs) z).2)).trans
    ((A.u i j).reads C.U (G.point z.val))

abbrev ref (v : left r) := g (parameter r v)
abbrev loop (v : left r) : Path (ref g v) (ref g v) := (AdmissibleBetti.turn v).map g.continuous


end SharpPeriods.MarkedLimit
