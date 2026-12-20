module

public import PeriodMarkedLimit.Untwist
public import PeriodMarkedLimit.Rational

@[expose] public section

/-!
# The limiting extension is classified by the leading units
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

def leader (i : Fin n) (j : Fin m) := Complex.exp (p.regular 0 i j)

include h t
omit [Smooth (affine B).hom] in
theorem adjusted (v : left r) (i : Fin n) (j : Fin m) (z : ℂ) :
    (model M).ratio i j (ref g v)/Complex.exp (limiting p v z i j)=Complex.exp (p.regular z i j) := by
  have e := (p.exp h v i j).trans (t (parameter r v) i j).symm
  change _/Complex.exp (p.log v.val i j-p.regular z i j)=_
  rw [← e,← Complex.exp_sub,sub_sub_cancel]

theorem splits (v : left r) :
    RationalHodge.Rational ((pair M).lattice.carrier (ref g v)) (graph M (ref g v) (limiting p v 0)) ↔
      ∀ i j,DeligneLineExtension.Torsion (leader p i j) := by
  rw [MarkedVariation.graph,MarkedVariation.rational_map (read M _) (integral M _)]
  refine (Extension.criterion (model M) (ref g v) _).trans ?_
  simp only [adjusted M g p h t,leader]

omit [Smooth (affine B).hom] in
theorem leaders (v : left r) {f' : Data n m} (a : Parts f') (q : a.Valid r) (e : Reads (model M) g f') :
    leader p=leader a := by
  have b := (MarkedDisc.agrees (model M) g p h t a q e v).self_of_nhds
  funext i j
  unfold leader
  rw [← adjusted M g p h t v,← adjusted M g a q e v,b]


end SharpPeriods.MarkedLimit
