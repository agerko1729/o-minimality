module

public import PeriodReducible.Members
public import PeriodFormalComparison.Pair

@[expose] public section

/-!
# Identification with the intrinsic completed cohomology of a smooth pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry AlgebraicPairs SmoothProj.Closed FormalUnion

open FormalComparison.Pair (point above)

namespace Member

variable {X : Scheme.{0}} {K : Type} [Field K] {m : ℕ} {R : Koszul.Face (Fin m) → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  {T : Sheaves.Space K R} (D : Atlas T X) (V : Member X)

abbrev Rings (j : FormalComparison.Pair.Vertex m) := D.Rings (V.f j.1) j.2

def Standard := ∀ i t, Algebra.IsStandardSmooth K (D.Rings (V.f i) t)

variable (hq : T.Quotient) (hl : T.Localized) (he : V.Standard D)

def smoothPair : Filtered.SmoothPair (K := K) (V.Rings D) where
  space i := D.space (V.f i)
  quotient i := D.quotient (V.f i) hq
  localized i := D.localized (V.f i) hl
  smooth j := by have := he j.1 j.2; exact SmoothProj.ordinary
  pull := D.map (V.f 0) (V.f 1) V.mark V.commutes
  ratios := D.coordinates (V.f 0) (V.f 1) V.mark V.commutes

theorem restriction {i j : Fin 2} (h : Filtered.arrow.below i j) (a : Koszul.Face (Fin m)) :
    ((V.smoothPair D hq hl he).embedded.map h a).comp (D.proj (V.f i) a) = D.proj (V.f j) a :=
  Filtered.equal T hq _ _ (fun c => (V.smoothPair D hq hl he).embedded.ratios h a c)

def projection : Embeddings.Hom (V.support D).variety (FormalComparison.Pair.cover (V.smoothPair D hq hl he).embedded) where
  map i := D.proj (V.f (point i).1) (point i).2
  comm i j g := by
    let h := above g
    let v := point i
    let w := point j
    let l := (V.smoothPair D hq hl he).embedded.map h.1 v.2
    change ((D.res (V.f w.1) h.2).comp l).comp (D.proj (V.f v.1) v.2) = (D.proj (V.f w.1) w.2).comp (T.res h.2)
    have hx : l.comp (D.proj (V.f v.1) v.2) = D.proj (V.f w.1) v.2 := V.restriction D hq hl he h.1 v.2
    rw [AlgHom.comp_assoc,hx]
    exact AlgHom.ext (D.res_proj (V.f w.1) h.2)
  along _ _ hx := Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem closed_projection : (V.projection D hq hl he).Closed := by
  intro i
  refine ⟨D.onto _ _,?_⟩
  ext x
  exact Ideal.Quotient.eq_zero_iff_mem.symm

variable [Algebra ℂ K] [∀ i, Algebra.FiniteType K (R i)] {n : ℕ} (Q : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ)

include hq hl he in
theorem origin : Mixed.Origin (FormalComparison.intrinsic Q (FormalConnection.gauss (V.support D).variety k)) :=
  FormalComparison.Pair.presented _ Q _ (V.closed_projection D hq hl he) k

end Member

end SharpPeriods.Reducible
