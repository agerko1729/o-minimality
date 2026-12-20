module

public import PeriodCompactLimits.Model

@[expose] public section

/-!
# Pointwise fixation in weight one determines real monodromy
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



open DeligneStrata (Structure)
open DeligneSystems (Admissible Realized Identifies index)
variable (M : Structure P)

open DeligneGeometry (Mixed)
theorem opposed {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (Z : Mixed L)
    (f : Module.End ℂ V) (r : MapsTo f L (RationalHodge.fractions L)) (t : Z.W 1=⊤)
    (h : ∀ x∈Z.F 1,f x=x) (w : ∀ x∈Z.W 0,f x=x) (y : V) : f y=y := by
  let J := Deligne.Conjugation.lattice Z.full
  have v : y∈Z.W 1 := t.symm ▸ Submodule.mem_top
  obtain ⟨p,hp,b,hb,rfl⟩ := Submodule.mem_sup.mp ((Z.opposed 1).spans false 1 v)
  obtain ⟨z,hz,k,hk,rfl⟩ := Submodule.mem_sup.mp hp
  have g : f k=k := J.invol.injective
    ((RationalHodge.natural Z.full Z.full f r k).trans (h _ hk.1))
  rw [map_add,map_add,h _ hz.1,g,w _ hb]

namespace Model
variable {b B M} (a : Model b B M)
include a
omit [Fintype ι] in
theorem fixes {x : Point S} (γ : Path x x) (k : ∀ i,Move P γ (b i x)=b i x) (v : V P x) : Move P γ v=v := by
  let f := (Move P γ).toLinearMap
  have t : MapsTo f (P.lattice.carrier x) (RationalHodge.fractions (P.lattice.carrier x)) :=
    fun _ d => RationalHodge.integral _ ((RationalHodge.lattice P γ 1 γ.target _).mpr d)
  refine opposed (M x) f t (a.top x) ?_ ?_ v
  · have u : (M x).F 1≤(f-LinearMap.id).ker := by
      change DeligneStrata.F M 1 x≤_
      rw [a.hodge,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact sub_eq_zero.mpr (k i)
    exact fun _ g => sub_eq_zero.mp (u g)
  rw [a.bottom]
  rintro _ ⟨p,rfl⟩
  exact B.move γ p
end Model

end SharpPeriods.CompactLimits
