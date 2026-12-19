module

public import PeriodGenericCover.Slots
public import PeriodGenericCover.Morphisms

@[expose] public section

/-!
# Affine algebra diagrams for pairs over a field
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] {m : ℕ} (f : X ⟶ Spec (.of K))
  (V : Member X) (U : Opens X m)

def Covers := ∀ x : V.Y 0, ∃ a, V.f 0 x ∈ U a

abbrev RegionAt (i : Index m) (R : Type) [CommRing R] [Algebra K R] :=
  Region f V (role i) (on U i : Set X) R

/-- Each coordinate ring is the actual affine coordinate ring, with
the specified restrictions. An ambient presentation can be passed
to its quotient by the comparison theorem. -/
structure Realizes (A : Covering m K) where
  chart (i) : RegionAt f V U i (A.ring i)
  zero (i) : A.ideal i = ⊥
  maps {i j} (e : Le i j) : (chart i).Induces (chart j) (A.restrict _ _ e)

variable {f V U} {A : Covering m K} (D : Realizes f V U A)

include D in
theorem Realizes.finite [LocallyOfFiniteType f] (i : Index m) : Algebra.FiniteType K (A.ring i) :=
  (D.chart i).finite

theorem Realizes.covers (i : Index m) {l : ℕ} (W : Opens X l) (h : Covers V W)
    (x : PrimeSpectrum (A.ring i)) : ∃ a, (D.chart i).into x ∈ W a := by
  obtain ⟨v,hv⟩ := V.arrows (Fin.zero_le (role i))
  have he := congrArg (fun g : V.Y (role i) ⟶ X => g ((D.chart i).inc x)) hv
  change V.f 0 (v ((D.chart i).inc x)) = (D.chart i).into x at he
  rw [← he]
  exact h _

variable {R : Index m → Type} [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)]
  (B : ∀ i, RegionAt f V U i (R i))

def arrow {i j} (e : Le i j) := ((B i).exists_map (B j) (above e).1 (restrict U e)).choose

theorem arrow_eq {i j} (e : Le i j) : (B i).Induces (B j) (arrow B e) :=
  ((B i).exists_map (B j) (above e).1 (restrict U e)).choose_spec

def diagram : Covering m K where
  ring := R
  comm _ := inferInstance
  alg _ := inferInstance
  ideal _ := ⊥
  restrict _ _ e := arrow B e
  id i := (B i).unique _ (arrow_eq B _) (B i).identity
  comp i j k e t := (B i).unique (B k)
    ((B i).composite (B j) (B k) (arrow_eq B e) (arrow_eq B t)) (arrow_eq B _)
  along _ _ _ := bot_le

def realize : Realizes f V U (diagram B) := ⟨B,fun _ => rfl,arrow_eq B⟩

variable (f V U)

def Affine := ∀ a, IsAffineOpen (U a)

theorem affine_inter [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    (ha : Affine U) (i : Index m) : IsAffineOpen (on U i) := by
  have hn : (names i).Nonempty := Finset.nonempty_iff_ne_empty.mpr (point i).2.prop
  have h (s : Finset (Fin m)) : s.Nonempty → IsAffineOpen (s.inf U) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t _ ih =>
      intro _
      by_cases he : t.Nonempty
      · rw [Finset.inf_insert]; exact (ha a).inf (ih he)
      · rw [Finset.not_nonempty_iff_eq_empty.mp he]; simpa using ha a
  exact h _ hn

theorem existence [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from X))]
    (ha : Affine U) : ∃ A : Covering m K, Nonempty (Realizes f V U A) := by
  let H (i : Index m) := (affine_inter U ha i).preimage (V.f (role i))
  let S (i : Index m) := Γ(V.Y (role i), V.f (role i) ⁻¹ᵁ on U i)
  let (i : Index m) : Algebra K (S i) := (Spec.preimage ((H i).fromSpec ≫ V.f (role i) ≫ f)).hom.toAlgebra
  let C (i : Index m) : RegionAt f V U i (S i) :=
    ⟨(H i).fromSpec,inferInstance,(H i).range_fromSpec,(Spec.map_preimage _).symm⟩
  exact ⟨diagram C,⟨realize C⟩⟩

end SharpPeriods.GenericCover
