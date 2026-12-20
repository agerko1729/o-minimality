module

public import PeriodRelativeBettiCone.Computes
public import PeriodRelativeBettiComplex.Augment

@[expose] public section

/-!
# Computing a pair from two absolute resolutions and a map between them
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Topology Cycles.Chains

variable {X Y : TopCat.{0}} {D E : Object} (f : E.Hom D) (i : C(Y,X))

abbrev Object.Hom.tail := f.rows.tail.map
abbrev Object.Hom.cone := f.tail.cone

def asMap (e : X ≃ₜ Y) : C(X,Y) := ⟨e,e.continuous⟩

structure Span where
  ambient : D.X 0 ≃ₜ X
  marked : E.X 0 ≃ₜ Y
  square : ∀ x, ambient (f.app 0 x) = i (marked x)

namespace Span

variable {f i} (S : Span f i)

def down : Square f.tail (send i) where
  a := (send (asMap S.marked)).comp E.rows.augment
  b := (send (asMap S.ambient)).comp D.rows.augment
  law x := by
    change send (asMap S.ambient) (D.rows.step 0 (f.rows.atRow 1 (x 0))) = _
    rw [f.rows.law]
    exact send_eq _ _ _ _ S.square _

def project (k : ℕ) := (evaluateCone k i).comp S.down.map.toLinear

def first : C(D.X 1,X) := (asMap S.ambient).comp (D.face 0 0)

theorem value (k : ℕ) (x : f.cone.V) : S.project k x = mapping S.first k (x.1 0 k) := by
  change send (asMap S.ambient) (alternating (D.faces.face 0) (x.1 0)) k = _
  rw [alternate_one]
  exact (mapping_comp _ _ _).symm

theorem quasi (he : E.Exact) (hd : D.Exact) : S.down.map.Quasi :=
  S.down.quasi ((send_homeo S.marked).comp (E.rows.quasi he))
    ((send_homeo S.ambient).comp (D.rows.quasi hd))

theorem computes (k : ℕ) (hi : IsEmbedding i) (he : E.Exact) (hd : D.Exact) :
    Computes (range i) k (S.project k) (f.cone.cycles k) (f.cone.bounds k) :=
  (computes_cone k i hi).quasi S.down.map (S.quasi he hd k)

end Span

end SharpPeriods.Hyperdescent
