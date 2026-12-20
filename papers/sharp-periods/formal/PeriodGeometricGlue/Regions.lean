module

public import PeriodGeometricGlue.Local

@[expose] public section

/-!
# Arithmetic free presentations over a common coordinate region
-/

namespace SharpPeriods.GeometricGlue

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods ApparentPeriods

set_option autoImplicit false

noncomputable section

/-!
## Cycle coordinates on the image of an affine chart
-/

section gPoint

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P}
namespace Tile
variable (T : Tile P)

def chart : Schemes.Chart S := ⟨_,T.enter⟩

theorem point {x : Schemes.Point S} (hx : Schemes.origin x ∈ T.O) :
    ∃ y ∈ Op.locus T.C.U, Schemes.along T.j y = x := by
  have he : x ∈ range T.chart.map := T.chart.image.symm.subset hx
  obtain ⟨b,hb⟩ := he
  refine ⟨Op.point T.C.U b,Op.mem ..,?_⟩
  exact (Category.assoc _ _ _).trans hb

def Computes (x : Schemes.Point S) (e : P.cycles x ≃ₗ[ℂ] Space T.r) :=
  ∀ y ∈ Op.locus T.C.U, Schemes.along T.j y = x → ∀ c : ApparentPeriods.Cycles P,
    e (c x) = T.C.vector y (T.link.cycle y (c (Schemes.along T.j y)))

theorem coordinates {x : Schemes.Point S} (hx : Schemes.origin x ∈ T.O) :
    ∃ e, T.Computes x e := by
  obtain ⟨y,hy,rfl⟩ := T.point hx
  refine ⟨(T.link.cycle y).trans (T.C.linear y hy),fun z _ hz c => ?_⟩
  have he := (Schemes.along_embedding T.j).injective hz
  subst z
  rfl

def coord (x : Schemes.Point S) : P.cycles x →ₗ[ℂ] Space T.r :=
  if hx : Schemes.origin x ∈ T.O then (T.coordinates hx).choose.toLinearMap else 0

theorem bijective {x : Schemes.Point S} (hx : Schemes.origin x ∈ T.O) : Bijective (T.coord x) := by
  rw [coord,dite_eq_left hx]
  exact (T.coordinates hx).choose.bijective

theorem coord_eq {x : Schemes.Point S} (hx : Schemes.origin x ∈ T.O) (y : Schemes.Point T.X)
    (hy : y ∈ Op.locus T.C.U) (he : Schemes.along T.j y = x) (c : ApparentPeriods.Cycles P) :
    T.coord x (c x) = T.C.vector y (T.link.cycle y (c (Schemes.along T.j y))) := by
  rw [coord,dite_eq_left hx]
  exact (T.coordinates hx).choose_spec _ hy he c
end Tile

end gPoint

/-!
## Coordinate neighborhoods on the base scheme
-/

section gArea

open scoped Classical Topology AlgebraicGeometry Schemes AffineArithmetic
open SharpLN.LN
variable (S : Schemes.Space)

structure Region where
  U : Op S
  [standard : Algebra.IsStandardSmooth ℂ (Op.ring U)]
  [nz : Nontrivial (Op.ring U)]
  n : ℕ
  t : Fin n → Op.ring U
  d : Fin n → Derivation ℂ (Op.ring U) (Op.ring U)
  hc : Variation.Coordinates t d

attribute [instance] Region.standard Region.nz

namespace Region
variable {S} (V : Region S)
abbrev ring := Op.ring V.U
def frame := AffineArithmetic.coframe V.hc
abbrev base := FreeConnection.space V.ring
abbrev inclusion := (Op.chart V.U).enter
def place := Schemes.along V.inclusion

theorem range : Set.range V.inclusion.left = V.U.val := V.U.property.range_fromSpec

theorem place_eq (x : Schemes.Point V.base) : V.place x = Op.point V.U (FreeConnection.read x) := by
  change x ≫ V.inclusion = Schemes.specMap (Schemes.algebraMapOf x) ≫ V.inclusion
  rw [Schemes.spec_recover]

theorem mem (x : Schemes.Point V.base) : V.place x ∈ Op.locus V.U := by rw [place_eq]; exact Op.mem ..

theorem onto {x : Schemes.Point S} (hx : x ∈ Op.locus V.U) : ∃ z, V.place z = x :=
  ⟨Schemes.specMap (Op.char V.U hx),Op.point_char V.U hx⟩

theorem value (x : Schemes.Point V.base) (a : V.ring) : Op.value V.U a (V.place x) = FreeConnection.read x a := by
  rw [place_eq,RationalMorphism.value]

variable [Smooth S.hom]

theorem near {U : S.left.Opens} {x : S.left} (hx : x ∈ U) :
    ∃ V : Region S, x ∈ V.U.val ∧ V.U.val ≤ U := by
  obtain ⟨V,hv,hu,hs⟩ := Op.standard U x hx
  let _ := Frame.nontrivial hv
  obtain ⟨n,t,d,h⟩ := Variation.SmoothBase.standard_coordinates (Op.ring V)
  exact ⟨⟨V,n,t,d,h⟩,hv,hu⟩

end Region

end gArea

/-!
## Arithmetic free presentations over a common coordinate region
-/

section gModel

open scoped Classical Topology AlgebraicGeometry Schemes
open SharpLN.LN
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

variable {P}
namespace Tile
variable (T : Tile P)

open scoped AffineArithmetic
open FreeConnection
variable (V : Region S) (h : V.U.val ≤ T.O)

include h in
theorem ranges : range V.inclusion.left ⊆ range T.enter.left := by
  rw [V.range,← T.enter.left.coe_opensRange]; exact h

def map : T.C.ring →ₐ[ℂ] V.ring := by
  let f := Schemes.algebraMapOf (Schemes.lift T.enter V.inclusion (T.ranges V h))
  exact f

def source : Schemes.Point V.base → Schemes.Point T.X := ArithmeticPullback.base T.C (T.map V h)

theorem same (x : Schemes.Point V.base) : Schemes.along T.j (T.source V h x) = V.place x := by
  rw [source,ArithmeticPullback.base_eq]
  change (x ≫ Schemes.specMap (T.map V h) ≫ (Op.chart T.C.U).enter) ≫ T.j = x ≫ V.inclusion
  erw [Category.assoc,Category.assoc,show (Op.chart T.C.U).enter ≫ T.j = T.enter from rfl,map,
    Schemes.spec_recover,Schemes.lift_fac]

def system : FormalConnection.Flat V.ring (Fin T.r → V.ring) := ArithmeticPullback.connection T.C (T.map V h) T.F
abbrev realization := model V.frame (T.system V h)

theorem global : WeylKatz.Bundle.Global (T.realization V h) := by
  obtain ⟨Q,_⟩ := IntegralModels.chart T.C T.F T.arithmetic finite_empty
  exact ArithmeticPullback.global _ _ (T.map V h) V.frame (AffineArithmetic.chart_global T.C T.F ⟨Q⟩)

def localLink : Link P V.place (T.realization V h) where
  cont := Schemes.continuous_along _
  cycle x := (LinearEquiv.ofBijective (T.coord _) (T.bijective (h (V.mem x)))).trans (row x T.r).symm
  flat U hU c hc := by
    let f := ArithmeticPullback.affine T.C (T.map V h) V.frame T.F
    have he := f.solutions (T.link.flat U hU c hc)
    have hv : T.source V h ⁻¹' (Schemes.along T.j ⁻¹' U) = V.place ⁻¹' U := by
      ext x
      change Schemes.along T.j (T.source V h x) ∈ U ↔ V.place x ∈ U
      rw [T.same]
    have eqn (x : Schemes.Point V.base) :
        f.equiv x (T.link.cycle _ (c (Schemes.along T.j (T.source V h x)))) =
          (row x T.r).symm (T.coord _ (c (V.place x))) := by
      rw [T.coord_eq (h (V.mem x)) _ (ArithmeticPullback.mem T.C _ _) (T.same V h x) c]
      rfl
    change Horizontal _ (T.source V h ⁻¹' _) (fun x => f.equiv x (T.link.cycle _ (c (Schemes.along T.j (T.source V h x))))) at he
    rw [hv,funext eqn] at he
    exact he

theorem row_eq (x : Schemes.Point V.base) (c : P.cycles (V.place x)) :
    row x T.r ((T.localLink V h).cycle x c) = T.coord (V.place x) c :=
  LinearEquiv.apply_symm_apply ..
end Tile

end gModel

end
end SharpPeriods.GeometricGlue
