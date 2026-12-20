module

public import PeriodSaitoPolarizations

@[expose] public section

/-!
# Rank of an intersection with an arbitrary inverse image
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



theorem count {G B : Type} [AddCommGroup G] [Module ℂ G] [AddCommGroup B] [Module ℂ B]
    [FiniteDimensional ℂ G] [FiniteDimensional ℂ B] (f : G →ₗ[ℂ] B) (X : Submodule ℂ G) (Y : Submodule ℂ B) :
    dim (X⊓Y.comap f)+dim (X.map f⊔Y)=dim X+dim Y := by
  have v := KashiwaraNumbers.nullity f X
  have w := KashiwaraNumbers.nullity f (X⊓Y.comap f)
  have t : (X⊓Y.comap f).map f=X.map f⊓Y := by
    refine le_antisymm (fun _ h => ?_) (fun _ h => ?_)
    · obtain ⟨x,⟨a,b⟩,rfl⟩ := h
      exact ⟨⟨x,a,rfl⟩,b⟩
    obtain ⟨⟨x,a,rfl⟩,b⟩ := h
    exact ⟨x,⟨a,b⟩,rfl⟩
  have a : f.ker ≤ Y.comap f := fun x e => by change f x∈Y;rw [LinearMap.mem_ker.mp e];exact Y.zero_mem
  rw [t,inf_assoc,inf_eq_right.mpr a] at w
  have h := Submodule.finrank_sup_add_finrank_inf_eq (X.map f) Y
  unfold dim at *
  omega

variable {Q : Pair S} (f : Map P Q) (X : Flag P) (Y : Flag Q)
  {r t : ℤ} (D : PerversePeriods.Realization P r) (E : PerversePeriods.Realization Q t)

abbrev source := X ⊓ pre f Y
abbrev target := f.sub X ⊔ Y

theorem formula (x : Point S) : rank (source f X Y) x+rank (target f X Y) x=rank X x+rank Y x := by
  let _ := MixedFlags.finite P x
  let _ := MixedFlags.finite Q x
  have h := count (f.field x) (X x) (Y x)
  change (rank (source f X Y) x:ℤ)+rank (target f X Y) x=(rank X x:ℤ)+rank Y x at h
  omega

theorem upper (s : HodgeFlags.Step D.image X) (t : HodgeFlags.Step E.image Y) (x : Point S) :
    ∀ᶠ y in MixedFlags.near x,rank (source f X Y) y≤rank (source f X Y) x := by
  have w := MixedFlags.sum E.image _ _ (f.generated D E (MixedFlags.generated _ _ s)) (MixedFlags.generated _ _ t)
  filter_upwards [MixedFlags.lower _ (target f X Y) w x,MixedFlags.locally_constant _ _ s x,
    MixedFlags.locally_constant _ _ t x] with y h a b
  have u := formula f X Y x
  have v := formula f X Y y
  omega

theorem constant (a : Constant X) (b : Constant Y) (c : Constant (source f X Y)) : Constant (target f X Y) := by
  intro x
  filter_upwards [a x,b x,c x] with y t u v
  have q := formula f X Y x
  have w := formula f X Y y
  omega


end SharpPeriods.SaitoPreimages
