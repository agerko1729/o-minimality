module

public import PeriodSaitoInvariant.Operator
public import PeriodSaitoNearby.Stalk

@[expose] public section

/-!
# The rational projector on the actual cohomology of the pair
-/

noncomputable section

namespace SharpPeriods.SaitoInvariant

open Function Set AlgebraicGeometry GeometricPeriods Deligne DeligneGeometry
open RelativeBetti.Monodromy (scalar)
open AdmissibleBetti (NC MC Q Weights Filtration C2)
open MixedComparison (V)
open scoped Schemes Classical
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}
  {s : Schemes.Point S} {γ : Path s s} {W : AdmissibleBetti.Filtration P l} {c : Fin l → ℤ}
open KashiwaraWeights (steps Chain Nearby Extensions)
open AdmissibleBetti (NQ MQ rational)
open MixedSubobjects (ofMixed)
open AdmissibleBetti (TC TQ)
open KashiwaraGlue (openStar openShriek)
open SaitoNearby (Stalk Matches)
local notation "A" => TC P γ
local notation "B" => TQ P γ
local notation "N" => NC P γ
local notation "J" => NQ P γ
local notation "U" => steps (W s) c
local notation "L" => steps (AdmissibleBetti.rational W s) c
local notation "M" => MQ γ W c
local notation "v" => LinearMap.toAddMonoidHom (scalar P s)


scoped instance complexFinite (P : Pair S) (s : Schemes.Point S) : FiniteDimensional ℂ (V P s) := by
  obtain ⟨_,_,t,_⟩ := AdmissibleBetti.bases P s
  exact Module.Finite.of_basis t

scoped instance rationalFinite (P : Pair S) (s : Schemes.Point S) : FiniteDimensional ℚ (Q P s) := by
  obtain ⟨_,t,_,_⟩ := AdmissibleBetti.bases P s
  exact Module.Finite.of_basis t

theorem realProject : MapsTo (part A) (P.lattice.carrier s) (RationalHodge.fractions (P.lattice.carrier s)) := by
  intro x hx
  have t := RationalHodge.integral _ hx
  rw [← AdmissibleBetti.fractions] at t ⊢
  obtain ⟨y,rfl⟩ := t
  exact ⟨part B y,(natural B A v (fun i => (RelativeBetti.Monodromy.move_value P γ i).symm) y).symm⟩

variable (Z : Mixed (P.lattice.carrier s))
structure Original (γ : Path s s) (W : Filtration P l) (c : Fin l → ℤ) : Prop where
  act : Action (TC P γ) (NC P γ) (steps (W s) c) Z.W
  projector : Z.Maps Z (part (TC P γ))
  sub : (ofMixed Z).Sub (fixed (TC P γ))
  openImage : ∀ k,Matches v (fixed (TQ P γ)⊓openStar (NQ P γ) (steps (rational W s) c) (MQ γ W c) k)
    (fixed (TC P γ)⊓openStar (NC P γ) (steps (W s) c) Z.W k)
  zero : ∀ k,Matches v (fixed (TQ P γ)⊓openShriek (NQ P γ) (steps (rational W s) c) (MQ γ W c) k)
    (fixed (TC P γ)⊓openShriek (NC P γ) (steps (W s) c) Z.W k)
  image : ∀ k,Matches v (fixed (TQ P γ)⊓(openStar (NQ P γ) (steps (rational W s) c) (MQ γ W c) k⊓(NQ P γ).range))
    (fixed (TC P γ)⊓(openStar (NC P γ) (steps (W s) c) Z.W k⊓(NC P γ).range))

theorem original (t : Stalk γ W c Z) (w : Weights W c) (m : StrictMono c)
    (j : ∀ i,MapsTo (part A) (Z.F i) (Z.F i)) : Original Z γ W c := by
  let e : Chain (W s) c := ⟨w.first _,w.last _,w.increases _,m⟩
  have p : Action A N U Z.W := action A e (w.complex γ).stable (e.reverse t.nearby.relative)
  have f : Z.Maps Z (part A) := ⟨realProject,p.relative,j⟩
  have a (x : Q P s) : A (v x)=v (B x) := (RelativeBetti.Monodromy.move_value P γ x).symm
  have i : Injective v := RelativeBetti.Monodromy.injective P s
  refine ⟨p,f,?_,fun k => descend B A (t.agrees.direct k) a i (p.star k),
    fun k => descend B A (t.agrees.zero k) a i (p.shriek k),fun k => ?_⟩
  · rw [← image A];exact (MixedSubobjects.mixed f).range
  exact descend B A (t.agrees.image k) a i (fun _ b => ⟨p.star k b.1,p.range b.2⟩)


end SharpPeriods.SaitoInvariant
