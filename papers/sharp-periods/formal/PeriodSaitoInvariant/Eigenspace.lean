module

public import PeriodSaitoInvariant.Hodge

@[expose] public section

/-!
# The geometric comparison restricted to the actual unipotent eigenspace
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Set Function Filter Matrix AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry
open BoundaryTransport (Tube H W loop)
open Exponential (Mat turn)
open Hodge (Vec)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology Matrix.Norms.Operator
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} [NeZero e] {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
local notation "π₀" => part (AdmissibleBetti.TC P (loop D C G Y a ha))
local notation "g₀" => H D C G Y z
open BoundaryV (induced forward)
open BoundaryFiltered (fromVanishing intoBetti)
open KashiwaraDisc (point Limit centers)
open KashiwaraGlue (openStar)
open SaitoCurve (star middle)
local notation "γ" => loop D C G Y a ha
local notation "A" => BoundaryMixed.matrix D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "R" => AdmissibleBetti.TC P γ
local notation "N" => AdmissibleBetti.NC P γ
local notation "I₁" => fixed R
local notation "U" => KashiwaraWeights.steps (weights T (point D C G Y z)) (centers k)
local notation "L" => SaitoCurve.W T D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "M" => SaitoCurve.M T D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G)) (0+1)
local notation "s" => BoundaryNearby.regular D C (RelativeBetti.DiscMonodromy.Germ.germ (BoundaryTransport.Tube.toGerm G))
open scoped CurveTest CurveTest.DiscGerm
variable (u : BoundaryV.Gr (BoundaryMixed.matrix D C G.toGerm.germ) (0+1) ≃ₗ[ℂ] ↥(BoundaryCycles.nearby D C G Y a ha (0+1)))
  (v : BoundaryFiltered.Identifies T D h C G Y Q a ha u)
  (Z : Mixed (P.lattice.carrier (point D C G Y z))) (w : Limit T D C G Y Q a ha Z)
local notation "j" => intoBetti D C G Y a ha u
local notation "J" => fromVanishing D C G Y a ha u

theorem space : BoundaryCycles.nearby D C G Y a ha (0+1)=I₁ := by
  have t : Complex.exp (-turn*((0+1:ℚ):ℂ))=1 := by
    rw [zero_add,Rat.cast_one,mul_one,Complex.exp_neg]
    simp [Exponential.turn]
  unfold BoundaryCycles.nearby
  rw [t]

theorem injects : Injective j := Subtype.val_injective.comp u.injective

theorem maps_step (X : Submodule ℂ (MixedComparison.V P (point D C G Y z))) :
    (X.comap j).map j=I₁⊓X := by
  rw [← space D C G Y a ha]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(u x).prop,hx⟩
  rintro y ⟨m,t⟩
  obtain ⟨x,r⟩ := u.surjective ⟨y,m⟩
  have o : j x=y := congrArg Subtype.val r
  exact ⟨x,show j x∈X from o.symm ▸ t,o⟩




end SharpPeriods.SaitoInvariant
