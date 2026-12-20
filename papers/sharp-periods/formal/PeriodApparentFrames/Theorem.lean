module

public import PeriodApparentFrames.Levels
public import PeriodIntegralTraits.Theorem

@[expose] public section

/-!
# A finite flat lattice from local horizontal triviality
-/

namespace SharpPeriods.ApparentFrames

open Set Function Filter ApparentMeromorphic AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## A meromorphic fundamental matrix from a horizontal trivialization
-/

section iFrame

open scoped Classical Topology AlgebraicGeometry Schemes Matrix AffineRings
open SharpLN.LN FreeConnection RationalEtale
variable {B : Type} [CommRing B] [Algebra ℂ B]

variable {r n : ℕ} (E : Coframe.Coordinates ℂ B (Fin n)) (F : FormalConnection.Flat B (Fin r → B))
  (L : Local (model E F)) (e : Space r ≃ₗ[ℂ] Space L.r)

def column (b : Fin r) := L.family (e (Pi.single b 1))

def matrix (p : Schemes.Point (space B)) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => row p r (column E F L e j p) i

theorem matrix_unit (p : Schemes.Point (space B)) (hp : p ∈ L.O) : IsUnit (matrix E F L e p).det := by
  let a := e.trans ((L.basis p hp).trans (row p r))
  have he : matrix E F L e p = LinearMap.toMatrix' a.toLinearMap := by
    ext i j
    rw [matrix,column,← L.eqn p hp,LinearMap.toMatrix'_apply]
    rfl
  rw [he,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y h
  apply a.injective
  simpa only [LinearMap.toMatrix'_mulVec,LinearEquiv.coe_coe] using h

variable (y : ℂ → Pt B)

theorem read_pair (w : Fin r → B) (b : Fin r) :
    pair y (matrix E F L e ∘ place y) w b = scalar y (column E F L e b) w := by
  funext z
  rw [scalar_eq]
  rfl

variable {s : ℝ} (T : Test (space B) 2) [AlgebraicGeometry.Smooth (space B).hom]

theorem meromorphic (hf : DefinableFrames (model E F)) (hs : 0 < s) (ht : T.O = ⊤)
    (ha : ∀ b z, T.allowed b z ↔ CurveComparison.number b ∈ disc s ∧ z = place y (CurveComparison.number b))
    (hy : ∀ z ∈ disc s, place y z ∈ L.O) (D : Derivation ℂ B B)
    (hh : ∀ z ∈ disc s, ApparentArcs.Analytic y z) (hd : ∀ z ∈ disc s, ApparentArcs.Moves y z D) :
    Mer (matrix E F L e ∘ place y) := by
  intro i j
  let w := standard B r i
  let u := column E F L e j
  have hu : Horizontal (model E F) L.O u := L.flat _
  have he : (fun z => (matrix E F L e ∘ place y) z i j) = scalar y u w :=
    funext fun z => (standard_eq y u i z).symm
  rw [he]
  apply ApparentMeromorphic.extend hs
  · exact fun z hz => (equation E F D y u w hu (hy _ hz) (hh _ hz) (hd _ hz)).1
  exact global_levels hf L.opened u hu s T (place y) ha hy ht (section_ w)

end iFrame

/-!
## The local-system condition on the larger space
-/

section iNear

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings
open RationalEtale FreeConnection
variable {X : Schemes.Space} {M : X.left.Modules} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

/-- Over a neighborhood of each point downstairs there is a full horizontal frame
on the inverse image. No analyticity estimate near its boundary is imposed. -/
def Framed (F : Connection M) (i : Schemes.Point X → Y) :=
  ∀ x, ∃ U ∈ 𝓝 x, ∃ L : Local F, i ⁻¹' U ⊆ L.O

theorem Framed.restrict {F : Connection M} {i : Schemes.Point X → Y} {j : Y → Z} (hf : Framed F (j ∘ i))
    (hj : Continuous j) : Framed F i := by
  intro x
  obtain ⟨U,hU,L,hL⟩ := hf (j x)
  exact ⟨j ⁻¹' U,hj.continuousAt hU,L,hL⟩

variable (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B]

def inclusion := Schemes.specMap (IsScalarTower.toAlgHom ℂ A B)

theorem along (x : Pt B) :
    Schemes.along (inclusion A B) (Schemes.specMap x) = Schemes.specMap (ApparentArcs.down x) :=
  (Schemes.spec_comp ..).symm

variable {A B} [Algebra.FormallyEtale A B] [Algebra.Smooth ℂ B] {r n : ℕ}
  (E : Coframe.Coordinates ℂ B (Fin n)) (F : FormalConnection.Flat B (Fin r → B))
open scoped AffineArithmetic
open SharpLN.LN

theorem track (hf : DefinableFrames (model E F)) {x : Pt A} {D : Derivation ℂ A A} {U : Set (Schemes.Point (space A))}
    (c : ApparentArcs.Curve (B := B) x D (Schemes.specMap ⁻¹' U))
    (L : Local (model E F)) (hL : Schemes.along (inclusion A B) ⁻¹' U ⊆ L.O) :
    Nonempty (Track F x D) := by
  have hy (z) (hz : z ∈ disc c.s) : place c.y z ∈ L.O := by
    apply hL
    rw [mem_preimage,place,comp_apply,along,c.projects z hz]
    exact c.inside z hz
  obtain ⟨z,hz⟩ := Filter.nonempty_of_mem (punctured c.pos)
  let e := ((L.basis _ (hy z hz)).trans (row _ r)).symm
  let G := matrix E F L e ∘ place c.y
  let δ := ApparentLattice.prolong A B D
  refine ⟨⟨c.toArc,c.y,?_,G,meromorphic E F L e c.y c.T hf c.pos c.all c.selects hy δ c.hol c.moves,?_,?_⟩⟩
  · filter_upwards [punctured c.pos] with z hz a
    exact congrArg (fun w : Pt A => w a) (c.projects _ hz)
  · filter_upwards [punctured c.pos] with z hz
    exact matrix_unit E F L e _ (hy _ hz)
  · intro w i
    dsimp only [G]
    rw [read_pair,read_pair]
    filter_upwards [punctured c.pos] with z hz
    exact (equation E F δ _ _ w (L.flat _) (hy _ hz) (c.hol _ hz) (c.moves _ hz)).2

end iNear

/-!
## Extension of a coframed affine system with apparent singularities
-/

section iMain

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings AffineArithmetic
open RationalEtale FreeConnection
variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B] [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B]
  (q : A) [IsLocalization.Away q B] {n m r : ℕ}
  {t : Fin n → A} {d : Fin n → Derivation ℂ A A} (hc : Variation.Coordinates t d)
  (E : Coframe.Coordinates ℂ B (Fin m)) (F : FormalConnection.Flat B (Fin r → B))
  (hf : DefinableFrames (model E F)) (h : Framed (model E F) (Schemes.along (inclusion A B)))

include hc hf h in
theorem curves : Curves F d q := by
  intro p l hq v x _ hd
  obtain ⟨U,hU,L,hL⟩ := h (Schemes.specMap x)
  obtain ⟨c⟩ := ApparentArcs.curves (B := B) hc q x _ (Schemes.continuous_spec.continuousAt hU) v hq hd
  exact track E F hf c L hL

include hc hf h in
theorem extension (hq : IsRegular q) : Nonempty (ApparentLattice.Extension F q) :=
  (curves q hc E F hf h).extension _ _ _ hc hq

include hc h in
theorem arithmetic (hq : IsRegular q) (hg : WeylKatz.Bundle.Global (model E F)) :
    Nonempty (ApparentLattice.Extension F q) :=
  extension q hc E F (hg.frames _) h hq

end iMain

/-!
## A finite flat lattice from local horizontal triviality
-/

section iVerified

open scoped Classical Topology AlgebraicGeometry Schemes AffineRings AffineArithmetic
open FreeConnection

def Claims : Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra A B] [IsScalarTower ℂ A B] [Algebra.FormallyEtale A B] [Algebra.Smooth ℂ B]
    (q : A) [IsLocalization.Away q B], IsRegular q → ∀ (n m r : ℕ)
    (t : Fin n → A) (d : Fin n → Derivation ℂ A A), Variation.Coordinates t d →
    ∀ (E : Coframe.Coordinates ℂ B (Fin m)) (F : FormalConnection.Flat B (Fin r → B)),
      DefinableFrames (model E F) → Framed (model E F) (Schemes.along (inclusion A B)) →
      Nonempty (ApparentLattice.Extension F q)

theorem verified : Claims := by
  intro A B _ _ _ _ _ _ _ _ _ q _ hq n m r t d hc E F hf h
  exact extension q hc E F hf h hq

end iVerified

end
end SharpPeriods.ApparentFrames
