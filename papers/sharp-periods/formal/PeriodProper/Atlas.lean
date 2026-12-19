module

public import PeriodProper.Comparison
public import PeriodProper.Reverse

@[expose] public section

/-!
# Building a projective family from its chart rings
-/

namespace SharpPeriods.Proper

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Smooth projective diagrams over a field
-/

section Sheaf

open SharpPeriods.Lattice Koszul
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] {X : Sheaves.Space K R}

theorem localizes_join (hl : X.Localized) (i j k : Face ι) (e : Sheaves.join i j = k) (g : i ≤ k) :
    Localized (X.res g).toRingHom (X.factor i j) := by
  subst k
  refine ⟨?_,(hl i j).1,(hl i j).2⟩
  have hu := (X.unit_factor _ _ (Sheaves.right i j)).pow 1
  rw [X.factor_rule g j 1,pow_one] at hu
  exact isUnit_of_mul_isUnit_right hu

theorem localizes (hl : X.Localized) {i j : Face ι} (g : i ≤ j) :
    Localized (X.res g).toRingHom (X.factor i j) :=
  localizes_join hl i j j (Subtype.ext (Finset.union_eq_right.mpr g)) g

variable [Fintype ι] (T : Spread.Family K (index ι) R)

/-- A smooth algebraic diagram on the standard projective opens.
The final compatibility is automatic for ordinary forms. -/
structure Atlas where
  space : Sheaves.Space K R
  quotient : space.Quotient
  localized : space.Localized
  same : ∀ i j (g : i ≤ j), @T.map i j g = space.res g
  backwards : ∀ i j (g : i ≤ j), Backwards (T.patch i) (T.patch j) (@T.map i j g)

namespace Atlas

variable {T} (B : Atlas T) {n : ℕ} {D : Calculus K (Fin n)} (h : Spread.Commuting D)

def projective : Projective (K := K) (T.absolute h).adapted.rel where
  space := B.space
  quotient := B.quotient
  localized := B.localized
  same i j g := congrArg AlgHom.toRingHom (B.same i j g)
  reversible i j g := by
    apply reversible (T.compatible (D := D) (i := i) (j := j) g) (B.backwards i j g)
      (q := B.space.factor i j)
    rw [B.same i j g]
    exact localizes B.localized g

end Atlas

end Sheaf

/-!
## Building a projective family from its chart rings
-/

section Models

open SharpPeriods.Lattice Koszul
open scoped Classical

variable {ι K : Type} [LinearOrder ι] [Fintype ι] [Field K] {R : Face ι → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] (X : Sheaves.Space K R)
  (P : ∀ i, Spread.Smooth K (R i))

structure Boundary : Prop where
  forward : ∀ i j (g : i ≤ j), (P i).Preserves (P j) (X.res g)
  backward : ∀ i j (g : i ≤ j), Backwards (P i) (P j) (X.res g)

omit [Fintype ι] in
theorem no_boundary (h : ∀ i, (P i).logarithmic = ∅) : Boundary X P := by
  refine ⟨fun i j g => ?_,fun i j g => ordinary _ _ _ (h j)⟩
  simp [Spread.Smooth.Preserves,h]

variable {X P}

def Boundary.family (h : Boundary X P) : Spread.Family K (index ι) R where
  patch := P
  map g := X.res g
  comp g f := AlgHom.ext fun a => X.comp g f a
  preserves g := h.forward _ _ g

def Boundary.atlas (h : Boundary X P) (hq : X.Quotient) (hl : X.Localized) : Atlas h.family :=
  ⟨X,hq,hl,fun _ _ _ => rfl,h.backward⟩

end Models

end
end SharpPeriods.Proper
