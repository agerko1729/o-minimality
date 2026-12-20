module

public import PeriodCompactRows
public import PeriodKashiwaraRank.Formal

@[expose] public section

/-!
# Rank preservation from a holomorphic lift modulo a parallel subspace
-/

noncomputable section

namespace SharpPeriods.CompactLimits

open Set Function Filter CategoryTheory AlgebraicGeometry
open GeometricPeriods PureCup RegularSections
open Schemes (Space Point along)
open DeligneCech (points)
open Hodge (Vec)
open MixedComparison (V)
open AlgebraicBundle (Op)
open CompactRows (Motion High value Extends Move line Regular)
open HodgeWeights (Flag)
open BoundaryInvariance (Frame)
open Matrix
open scoped Classical Schemes Topology AffineRings
set_option autoImplicit false
variable {S X : Space} [Smooth S.hom] {P : Pair S} {n : ℕ}
variable {d : ℤ} {D : PerversePeriods.Realization P d} {c : ℝ} (u : Frame D c)
  {ι : Type} [Fintype ι] (b : ι → Sect P) (B : Motion P X n)
  {e : ℕ} {he : 0<e} (Q : u.Chart he {0})



open BoundaryLattice (zero_separate)

theorem simultaneous {q : ι → ℂ → Prop} (h : ∀ i,∃ a,0≤a ∧ ∀ z,High z a → q i z) :
    ∃ a,0≤a ∧ ∀ z,High z a → ∀ i,q i z := by
  choose a p t using h
  exact ⟨∑ i,a i,Finset.sum_nonneg (fun i _ => p i),fun z r i => t i z
    (lt_of_le_of_lt (Finset.single_le_sum (fun j _ => p j) (Finset.mem_univ i)) r)⟩

abbrev Endpoints (x : Point S) := (B.shift x).range

variable {W F : Flag P}
theorem contain (w : HodgeFlags.Step D.image W) (k : ∀ x,Endpoints B x≤W x) :
    (line u B).range≤u.Limit Q W := by
  rintro _ ⟨p,rfl⟩
  exact CompactRows.belongs u (CompactRows.column u B p) zero_separate (mem_singleton _) Q w
    (fun x => k x ⟨p,rfl⟩)

theorem generator (t : ∀ i,∃ r,Extends u B (b i) r) (m : ∀ i x,b i x∈F x)
    (f : HodgeFlags.Step D.image F) (w : HodgeFlags.Step D.image W) (k : ∀ x,Endpoints B x≤W x) :
    ∃ a,0≤a ∧ ∀ z,High z a → ∀ i,value u (b i) z ᵥ* u.Y.M=value u (b i) z ∧
      value u (b i) z∈u.Limit Q F⊔u.Limit Q W := by
  apply simultaneous
  intro i
  obtain ⟨r,s⟩ := t i
  obtain ⟨g,h,j⟩ := s.2
  obtain ⟨v,_,p⟩ := CompactRows.fixed u B s
  have e := CompactRows.belongs u s zero_separate (mem_singleton _) Q f (m i)
  refine ⟨max g v,h.trans (le_max_left _ _),fun z hz => ⟨p _ ((le_max_right _ _).trans_lt hz),?_⟩⟩
  have a := contain u B Q w k ((j z ((le_max_left _ _).trans_lt hz)).2)
  exact Submodule.mem_sup.mpr ⟨_,e,_,a,by abel⟩

theorem images (t : ∀ i,∃ r,Extends u B (b i) r) (g : F=span b)
    (f : HodgeFlags.Step D.image F) (w : HodgeFlags.Step D.image W) (k : ∀ x,Endpoints B x≤W x) :
    ∀ᶠ y : ℂ in 𝓝[≠] 0,u.Actual Q F y≤u.Limit Q F⊔u.Limit Q W := by
  obtain ⟨a,_,j⟩ := generator u b B Q t (fun i x => g.symm ▸ Submodule.subset_span (mem_range_self i)) f w k
  filter_upwards [CompactRows.lift (c:=c) a e he,BoundaryDisc.near (c:=c/e)] with y q r
  obtain ⟨z,hz,hz',l,_⟩ := q
  rw [u.reads Q r hz l,Submodule.comap_equiv_eq_map_symm,Submodule.map_le_iff_le_comap,
    Submodule.map_le_iff_le_comap,show F (u.cover.p z)=_ from congrFun g _,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  change value u (b i) z ᵥ* BoundaryDisc.power Q.B (-Complex.log y)∈u.Limit Q F⊔u.Limit Q W
  rw [(CompactRows.covered Q (j z hz' i).1).2]
  exact (j z hz' i).2

end SharpPeriods.CompactLimits
