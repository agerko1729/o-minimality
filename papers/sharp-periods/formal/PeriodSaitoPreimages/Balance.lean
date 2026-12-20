module

public import PeriodSaitoPreimages.Rank

@[expose] public section

/-!
# Hodge number symmetry for mixed inverse images including the common kernel
-/

noncomputable section

namespace SharpPeriods.SaitoPreimages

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
open HodgeWeights (Flag)
open MixedFlags (rank sections read Constant Generated)
open KashiwaraNumbers (dim)
open BoundaryProjection (Map)
open DeligneInjection (pre)
open scoped BigOperators AlgebraicGeometry



open DeligneGeometry (Mixed)
open KashiwaraNumbers (Balanced Symmetric jump)
variable {G B : Type} [AddCommGroup G] [Module ℂ G] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ G] [FiniteDimensional ℂ B]
  {L : Set G} {K : Set B} {X : Mixed L} {Y : Mixed K} {f : G →ₗ[ℂ] B} (s : X.Maps Y f)

omit [FiniteDimensional ℂ G] in
include s in
theorem image (n : ℤ) : Balanced Y.F (f.range ⊓ Y.W (n-1)) (f.range ⊓ Y.W n) n := by
  let U := KashiwaraLimit.restrict Y.W f.range
  have a : Monotone U := fun _ _ h => inf_le_inf_left _ (Y.up h)
  have r (k) : RationalHodge.Rational K (U k) := by
    change RationalHodge.Rational K (f.range⊓Y.W k)
    rw [inf_comm,←(s.strict k).2]
    exact SaitoExact.RationalMap.push s.rational (X.rational k)
  have t : Symmetric Y.flags (U (n-1)) (U n) n :=
    fun b p => KashiwaraNumbers.opposed a n ((MixedSubobjects.mixed s).range n) b p
  exact KashiwaraNumbers.balance Y.full _ (r n) (r (n-1)) t

omit [FiniteDimensional ℂ B] in
theorem inverse (f : G →ₗ[ℂ] B) (A : Submodule ℂ B) : dim (A.comap f)=dim (f.range⊓A)+dim f.ker := by
  have w := KashiwaraNumbers.nullity f (A.comap f)
  have a : f.ker ≤ A.comap f := fun x e => by change f x∈A;rw [LinearMap.mem_ker.mp e];exact A.zero_mem
  rw [Submodule.map_comap_eq,inf_eq_right.mpr a] at w
  omega

include s in
theorem balance (n p : ℤ) :
    dim ((Y.W n⊓Y.F p).comap f)+dim ((Y.W n⊓Y.F (n+1-p)).comap f)+dim ((Y.W (n-1)).comap f)=
    dim ((Y.W (n-1)⊓Y.F p).comap f)+dim ((Y.W (n-1)⊓Y.F (n+1-p)).comap f)+dim ((Y.W n).comap f) := by
  have w := image s n p
  have a (k j) : Y.F j⊓(f.range⊓Y.W k)=f.range⊓(Y.W k⊓Y.F j) := by rw [inf_comm,inf_assoc]
  simp only [jump,a] at w
  simp only [inverse]
  omega


end SharpPeriods.SaitoPreimages
