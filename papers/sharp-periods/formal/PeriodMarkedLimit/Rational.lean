module

public import PeriodMarkedLimit.Matrix

@[expose] public section

/-!
# Rational splitting of an arbitrary logarithmic extension matrix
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


namespace Extension
open MarkedLine (Index Cuts)
open DeligneLineHodge (L W₀)
open PuncturePeriods (turn turn_ne)
open RationalHodge (Rational)
variable {S : Type} [TopologicalSpace S] (F : MarkedMotion.Family S n m) (x : S)
  (A : MarkedMotion.ArrayLog n m) (s : Cuts (F.distinct x))

def RationalEntries := ∀ (i : Fin n) (j : Fin m),∃ t:ℚ,(t:ℂ)=turn⁻¹*(s.logs j i-A i j)

theorem entries (e : Rational (L (F.a x) (F.b x)) (MarkedWeights.graph F x A)) : RationalEntries F x A s := by
  intro i j
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α:=ℂ))
  let w := lift F x A i
  obtain ⟨v,hv,ht⟩ := DeligneLineExtension.projects (f:=RelativeBetti.inc (MarkedLine.pair (F.a x) (F.b x)) 1)
    e w (mem F x A i) g
  have E (k : Index n m) : v (s.cycle ℂ k)=(g (w (s.cycle ℂ k)):ℂ) := by
    rw [← s.integer];exact ht _
  have a : v-w∈W₀ (F.distinct x) := by
    apply (DeligneLineHodge.circles _ s _).mpr
    intro k
    change v _ - lift F x A i _=0
    rw [E,show w=lift F x A i from rfl,circle]
    split <;> simp [hg]
  have t : v=w := sub_eq_zero.mp (Submodule.disjoint_def.mp
    (MarkedWeights.complement F x A).disjoint _ a ((MarkedWeights.graph F x A).sub_mem hv (mem F x A i)))
  subst v
  exact ⟨_,(E (.inl j)).symm.trans (ray F x A s i j)⟩

theorem rational (e : RationalEntries F x A s) :
    Rational (L (F.a x) (F.b x)) (MarkedWeights.graph F x A) := by
  apply (RationalHodge.rational_iff _ _).mpr
  rw [span_eq]
  apply DeligneTate.generated
  rintro _ ⟨i,rfl⟩
  have t : ∀ k : Index n m,∃c:ℚ,(c:ℂ)=lift F x A i (s.betti k) := by
    intro k
    rw [s.betti_apply]
    rcases k with j|k
    · rw [ray];exact e i j
    rw [circle]
    split
    · exact ⟨1,Rat.cast_one⟩
    exact ⟨0,Rat.cast_zero⟩
  choose c hc using t
  obtain ⟨d,hd,g⟩ := RationalHodge.common c
  refine ⟨d,hd,(s.lattice_iff _).mpr (fun k => ?_)⟩
  change ∃a:ℤ,(a:ℂ)=d • lift F x A i (s.betti k)
  rw [← hc];exact g k

theorem criterion : Rational (L (F.a x) (F.b x)) (MarkedWeights.graph F x A) ↔
    ∀ i j,DeligneLineExtension.Torsion (F.ratio i j x/Complex.exp (A i j)) := by
  let v := MarkedLine.cuts (F.distinct x)
  have h (i j) : F.ratio i j x=Complex.exp (v.logs j i) := (v.exp_logs j i).symm
  simp only [h,← Complex.exp_sub,DeligneLineExtension.exponential]
  exact ⟨entries F x A v,rational F x A v⟩
end Extension


end SharpPeriods.MarkedLimit
