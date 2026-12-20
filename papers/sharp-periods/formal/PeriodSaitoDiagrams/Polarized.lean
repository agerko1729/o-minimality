module

public import PeriodSaitoDiagrams.Sub

@[expose] public section

/-!
# Integral polarization of a jointly embedded family by a primitive sum of pullbacks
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

namespace Tests
variable {s : ℤ} (D : PerversePeriods.Realization P s) (n p : ℤ)

open SaitoPolarizations (Forms project pairing act)
variable (v : Ordinary M) {k : ℕ} (A : ∀j,Column (H j) (k-1) k k)

abbrev arrow (j : κ) := project (g j) (b.maps j) ((k:ℤ)-1) k
def form : Forms M (k-1) k :=
  fun x => ∑j,LinearMap.BilinForm.comp (A j x).H.B (b.arrow j x) (b.arrow j x)

theorem value (x : Point S) (y z) :
    b.form A x y z=∑j,(A j x).H.B (b.arrow j x y) (b.arrow j x z) := by
  unfold form
  rw [LinearMap.sum_apply,LinearMap.sum_apply]
  rfl

include v in
theorem positive : SaitoPolarizations.Scaled (b.form A) k := by
  intro x
  obtain ⟨C,r,t,u⟩ := MixedProducts.restricts (right g x) (fun i => b.maps i x) (fun i => A i x)
    (b.gives x) (v.effective x) rfl rfl
  refine ⟨C,r,by exact_mod_cast t,LinearMap.ext fun y => LinearMap.ext fun z => ?_⟩
  change C.H.B y z=(r:ℂ)*b.form A x y z
  rw [u,nsmul_eq_mul,b.value]

theorem preserves (p : ∀j,Preserved (w j) (pairing (A j))) : Preserved v (b.form A) := by
  intro x y γ t u
  rw [b.value,b.value]
  apply Finset.sum_congr rfl
  intro j _
  unfold arrow
  rw [SaitoPolarizations.commute v (w j),SaitoPolarizations.commute v (w j)]
  exact p j x y γ _ _

include b in
theorem columns (h : ∀j,All (w j)) : All v := by
  intro n
  choose B p using fun j => h j n
  exact SaitoPolarizations.scaled v _ (preserves b w v B p) (positive b v B)
end Tests


end SharpPeriods.SaitoDiagrams
