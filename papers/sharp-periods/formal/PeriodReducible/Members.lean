module

public import PeriodClosedProjective.Smooth
public import PeriodFormalComparison.Cover
public import PeriodFormalUnion.Support

@[expose] public section

/-!
# The closed supports of geometric pairs on a projective open cover
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Reducible

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry AlgebraicPairs SmoothProj.Closed FormalUnion

variable (X : Scheme.{0})

/-- Both members of a closed pair are embedded in the common scheme.
The arrow of the pair lies over that scheme. -/
structure Member where
  Y : Fin 2 → Scheme
  f : ∀ i, Y i ⟶ X
  closed : ∀ i, IsClosedImmersion (f i)
  mark : Y 1 ⟶ Y 0
  commutes : mark ≫ f 0 = f 1

attribute [instance] Member.closed

variable {X} (V : Member X)

theorem Member.arrows {i j : Fin 2} (h : i ≤ j) : ∃ g : V.Y j ⟶ V.Y i, g ≫ V.f i = V.f j := by
  by_cases he : i = j
  · subst j;exact ⟨𝟙 _,Category.id_comp _⟩
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  subst i;subst j
  exact ⟨V.mark,V.commutes⟩

def Member.set : Set (Fin 2 × X) := {x | x.2 ∈ Set.range (V.f x.1)}

variable {K : Type} [Field K] {m : ℕ} {R : Koszul.Face (Fin m) → Type}
  [∀ i, CommRing (R i)] [∀ i, Algebra K (R i)] (T : Sheaves.Space K R)

open FormalComparison.Pair (point above)

abbrev ground : Covering m K where
  ring i := R (point i).2
  comm _ := inferInstance
  alg _ := inferInstance
  ideal _ := ⊥
  restrict _ _ e := T.res (above e).2
  id _ := AlgHom.ext (T.id _)
  comp _ _ _ e e' := AlgHom.ext (T.comp (above e).2 (above e').2)
  along _ _ _ := bot_le

instance [∀ i, Algebra.FiniteType K (R i)] (j : Cech.Index m) : Algebra.FiniteType K ((ground T).ring j) :=
  inferInstanceAs (Algebra.FiniteType K (R (point j).2))

variable {T} (D : Atlas T X)

namespace Member

def support : Support (ground T) where
  ideal i := (D.cut (V.f (point i).1) (point i).2).ideal
  along i j e a ha := by
    let v := point i
    let w := point j
    have h : v.1 ≤ w.1 := (above e).1
    have l : v.2 ≤ w.2 := (above e).2
    obtain ⟨g,hg⟩ := V.arrows h
    let L := D.cut (V.f v.1) v.2
    let U := D.cut (V.f w.1) w.2
    have he : L.proj (K := K) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
    have hh : U.proj (K := K) (T.res l a) = 0 := by
      rw [← L.lift_proj U (T.res l) (D.natural l) g hg,he,map_zero]
    change T.res l a ∈ U.ideal
    exact Ideal.Quotient.eq_zero_iff_mem.mp hh

end Member

/-- In an affine chart the closed subscheme has the indicated
underlying zero set, regardless of nilpotents. -/
theorem preimage {Y : Scheme} {f : Y ⟶ X} {L : Type} [CommRing L]
    {i : Spec (.of L) ⟶ X} [IsOpenImmersion i] (C : Chart f i) (x : PrimeSpectrum L) :
    x ∈ PrimeSpectrum.zeroLocus C.ideal ↔ i x ∈ Set.range f := by
  let p := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk C.ideal))
  have hz : Set.range p = PrimeSpectrum.zeroLocus C.ideal := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk C.ideal)) = _
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
  have he (t) : i (p t) = f (C.inc t) := congrArg (fun v : Spec (.of C.ring) ⟶ X => v t) C.square.w
  rw [← hz]
  constructor
  · rintro ⟨y,rfl⟩;exact ⟨C.inc y,(he y).symm⟩
  · rintro ⟨y,hy⟩
    have hy' : y ∈ C.inc.opensRange := by
      rw [C.opens]
      change f y ∈ i.opensRange
      rw [hy]
      exact ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := hy'
    exact ⟨z,i.isOpenEmbedding.injective ((he z).trans hy)⟩

end SharpPeriods.Reducible
