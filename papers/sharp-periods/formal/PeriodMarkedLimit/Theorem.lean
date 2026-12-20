module

public import PeriodMarkedLimit.Structure
public import PeriodMarkedLimit.Leading

@[expose] public section

/-!
# The limit and relative monodromy of a degenerating marked curve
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

structure Result : Prop where
  logarithm : ∀ (v : left r) (b : (model M).V (ref g v)),
    log M g v (read M _ b)=read M _ (Exponential.turn • MarkedWeights.shear (model M) (ref g v) p.order b)
  removes : ∀ (u v : left r) (δ : Path (ref g u) (ref g v)),Lifted (g.comp (parameter r)) u v δ →
    ((upper M (ref g u)).map (forms (pair M) δ).toLinearMap).map (correction M g v u.val)=
      graph M (ref g v) (limiting p v (Complex.exp u.val))
  compare : ∀ (u v : left r) (δ : Path (ref g u) (ref g v)),Lifted (g.comp (parameter r)) u v δ →
    ((limit M g p u).F 1).map (forms (pair M) δ).toLinearMap=(limit M g p v).F 1
  holomorphic : ∀ v : left r,AnalyticAt ℂ (limiting p v) 0
  structure_limit : ∀ v : left r,DeligneTate.graded (limit M g p v) ∧
    RelativeMonodromy.Relative (log M g v) (W M (ref g v)) MarkedWeights.centers (limit M g p v).W ∧
    ∀ k,MapsTo (log M g v) ((limit M g p v).F k) ((limit M g p v).F (k-1))
  splitting : ∀ v : left r,RationalHodge.Rational ((pair M).lattice.carrier (ref g v)) ((limit M g p v).F 1) ↔
    ∀ i j,DeligneLineExtension.Torsion (leader p i j)
  independent : ∀ {f' : Data n m} (a : Parts f'),a.Valid r → Reads (model M) g f' →
    ∀ v : left r,limit M g p v=limit M g a v ∧ leader p=leader a

theorem result (h : p.Valid r) (t : Reads (model M) g f) : Result M g p where
  logarithm := monodromy M g p h t
  removes _ _ := untwist M g p h t
  compare _ _ δ l := transport M g p h t δ l 0
  holomorphic := MarkedDisc.analytic p
  structure_limit v := ⟨MarkedVariation.graded _ _ _,relative M g p v,lowers M g p v⟩
  splitting := splits M g p h t
  independent a q e v := ⟨canonical M g p h t v a q e,leaders M g p h t v a q e⟩

def Claims : Prop := ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Smooth (affine B).hom]
    {n m : ℕ} {P : Poles B n} (M : Marks P m) {r : ℝ} (g : C(punctured r,Pt B)),
    RelativeBetti.DiscMonodromy.Meromorphic g →
    ∃ (f : Data n m) (p : Parts f),∀ᶠ s in atBot,∃ e : s≤r,
      p.Valid s ∧ Reads (model M) (g.comp (inclusion e)) f ∧ Result M (g.comp (inclusion e)) p

theorem verified : Claims := by
  intro B _ _ _ n m P M r g hg
  obtain ⟨f,p,q⟩ := expansion M g hg
  exact ⟨f,p,q.mono fun _ ⟨e,h,t⟩ => ⟨e,h,t,result _ _ _ h t⟩⟩


end SharpPeriods.MarkedLimit
