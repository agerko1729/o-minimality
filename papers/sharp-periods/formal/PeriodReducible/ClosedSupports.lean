module

public import PeriodReducible.Locus
public import PeriodReducible.Members

@[expose] public section

/-!
# Closed supports and their actual scheme maps
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry AlgebraicPairs SmoothProj.Closed FormalUnion

open FormalComparison.Pair (point above)

variable {X : Scheme.{0}} {K : Type} [Field K] {m : ℕ} {R : Koszul.Face (Fin m) → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] {T : Sheaves.Space K R}
  (D : Atlas T X) (V : Member X)

def position (x : Points (ground T)) : Fin 2 × X :=
  ⟨(point x.1).1,D.inc (point x.1).2 x.2⟩

theorem supported : locus (V.support D) = position D ⁻¹' V.set := by
  ext ⟨i,x⟩
  exact preimage (D.cut (V.f (point i).1) (point i).2) x

namespace Member

/-- Actual affine coordinate rings on the two members. Their
defining ideals in the intrinsic diagram are zero. -/
abbrev diagram := (V.support D).variety.singular

def into (i : Cech.Index m) : Spec (.of ((V.diagram D).ring i)) ⟶ V.Y (point i).1 :=
  (D.cut (V.f (point i).1) (point i).2).inc

instance (i : Cech.Index m) : IsOpenImmersion (V.into D i) :=
  inferInstanceAs (IsOpenImmersion (D.cut (V.f (point i).1) (point i).2).inc)

theorem opens (i : Cech.Index m) : (V.into D i).opensRange = V.f (point i).1 ⁻¹ᵁ (D.inc (point i).2).opensRange :=
  (D.cut (V.f (point i).1) (point i).2).opens

/-- On every overlap and on the marked arrow the map in the
diagram is the given scheme map restricted to these opens. -/
theorem scheme_map {i j : Cech.Index m} (e : AlgebraicPairs.Le i j)
    (b : V.Y (point j).1 ⟶ V.Y (point i).1) (hb : b ≫ V.f (point i).1 = V.f (point j).1) :
    Spec.map (CommRingCat.ofHom ((V.diagram D).restrict i j e).toRingHom) ≫ V.into D i =
      V.into D j ≫ b := by
  let l := (above e).2
  let A := D.cut (V.f (point i).1) (point i).2
  let B := D.cut (V.f (point j).1) (point j).2
  let f := A.lift B (T.res l) (D.natural l) b hb
  have he : (V.diagram D).restrict i j e = f := by
    apply AlgHom.ext
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (A.lift_proj B (T.res l) (D.natural l) b hb y).symm
  rw [he]
  exact A.lift_inc B (T.res l) (D.natural l) b hb

end Member

theorem union_inverse {α β ι : Type} (f : α → β) (v : ι → Set β) (s : Finset ι) :
    s.sup (fun i => f ⁻¹' v i) = f ⁻¹' s.sup v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.sup_insert,Finset.sup_insert,ih];rfl

theorem intersection_inverse {α β ι : Type} (f : α → β) (v : ι → Set β) (s : Finset ι) :
    s.inf (fun i => f ⁻¹' v i) = f ⁻¹' s.inf v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.inf_insert,Finset.inf_insert,ih];rfl

end SharpPeriods.Reducible
