module

public import PeriodSaitoDiagrams.Orthogonal

@[expose] public section

/-!
# Path invariance of the quotient polarization and of the orthogonal lift
-/

noncomputable section

namespace SharpPeriods.SaitoDiagrams

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}
open MixedProducts (Generates Separates)
open BoundaryProjection (Map)
open SaitoPolarizations (Ordinary Column Ready All Preserved)
open DeligneDescentFlags (Maps)
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Pair S} {R : κ → Pair S}
  {N : ∀i,Structure (Q i)} {H : ∀j,Structure (R j)}
  (f : ∀i,Map (Q i) P) (g : ∀j,Map P (R j))


variable {f g} (a : Lifts f N M) (b : Tests g M H)
  (u : ∀i,Ordinary (N i)) (w : ∀j,Ordinary (H j))

namespace Lifts
variable {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ)
open MixedProducts (mixed combine layers)

open SaitoPolarizations (fiber Forms act project pairing)
open DeligneGradedMap (pr)
variable (v : Ordinary M) {k : ℕ} (A : ∀i,Column (N i) (k-1) k k)
local notation "j₀" => (k:ℤ)-1

variable (r : ∀i,Preserved (u i) (pairing (A i))) (γ : Path x y)

abbrev across := LinearEquiv.piCongrRight (fun i => act (u i) γ j₀ k)
local notation "δ" => across (k:=k) u γ

theorem intertwines (z) : a.toGrade y (δ z)=act v γ j₀ k (a.toGrade x z) := by
  change ∑i,a.arrow i y (act (u i) γ j₀ k (z i))=act v γ j₀ k (∑i,a.arrow i x (z i))
  rw [map_sum];exact Finset.sum_congr rfl fun i _ => SaitoPolarizations.commute (u i) v _ _ γ _

include r in
theorem preserved (t z) : (grade A y).H.B (δ t) (δ z)=(grade A x).H.B t z := by
  change MixedProducts.form _ _ _=MixedProducts.form _ _ _
  rw [MixedProducts.form_apply,MixedProducts.form_apply]
  exact Finset.sum_congr rfl fun i _ => r i x y γ _ _

include r in
theorem orthogonal (t) : a.lift A y (act v γ j₀ k t)=δ (a.lift A x t) := by
  have d : a.toGrade y (δ (a.lift A x t))=act v γ j₀ k t := by
    rw [a.intertwines u v γ]
    exact congrArg (act v γ j₀ k) ((a.fits A x).section_eq (a.onto x) t)
  have b : δ (a.lift A x t)∈DeligneOrthocomplement.ortho (grade A y) (a.toGrade y) := by
    apply (DeligneOrthocomplement.kills _ _ _).mpr
    intro z h
    obtain ⟨z,rfl⟩ := (δ).surjective z
    have e : z∈(a.toGrade (k:=k) x).ker := by
      apply LinearMap.mem_ker.mpr
      apply (act v γ j₀ k).injective
      rw [map_zero,←a.intertwines u v γ]
      exact h
    rw [preserved u A r γ]
    exact (DeligneOrthocomplement.kills _ _ _).mp ((a.fits A x).inside (a.onto x) t) z e
  rw [←d]
  let z : DeligneOrthocomplement.ortho (grade A y) (a.toGrade y) := ⟨_,b⟩
  exact congrArg Subtype.val (((a.fits A y).transfer (a.onto y)).symm_apply_apply z)

include r in
theorem preserves : Preserved v (a.form A) := by
  intro x y γ t z
  change (grade A y).H.B (a.lift A y _) (a.lift A y _)=(grade A x).H.B (a.lift A x t) (a.lift A x z)
  rw [a.orthogonal u v A r γ,a.orthogonal u v A r γ,preserved u A r γ]

include a in
theorem columns (h : ∀i,All (u i)) : All v := by
  intro n
  choose B t using fun i => h i n
  exact SaitoPolarizations.scaled v _ (preserves a u v B t) (positive a v B)
end Lifts


end SharpPeriods.SaitoDiagrams
