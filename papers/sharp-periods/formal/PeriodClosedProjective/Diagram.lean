module

public import PeriodClosedProjective.Smooth
public import PeriodCoframe.Theorem

@[expose] public section

/-!
# The differential system of smooth closed subschemes in projective space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.SmoothProj.Closed

open scoped BigOperators

open MvPolynomial Koszul AlgebraicGeometry CategoryTheory SharpPeriods.Lattice

variable {ι K R : Type} [Field K] [LinearOrder ι] [Fintype ι] [CommRing R] [Algebra K R]
  {𝒜 : ℕ → Submodule K R} [GradedRing 𝒜] {p : ι → R} {s : ℕ}
  {Y : Fin s → Scheme} (f : ∀ j, Y j ⟶ AlgebraicGeometry.Proj 𝒜) [∀ j, IsClosedImmersion (f j)]
  (u : ∀ i, p i ∈ 𝒜 1) (g : Function.Surjective (aeval p : MvPolynomial ι K →ₐ[K] R))
  [AlgebraicGeometry.Smooth (structureMap 𝒜)] [∀ j, AlgebraicGeometry.Smooth (f j ≫ structureMap 𝒜)]

def projective := (adapted_exists (Proj.standard K p 𝒜 u g) f).choose

def ambient := atlas (Proj.standard K p 𝒜 u g) (projective f u g)

def cover (j : Fin s) : (Y j).AffineOpenCover :=
  affineCover (Proj.standard K p 𝒜 u g) (projective f u g) (f j) u g

abbrev Size := (projective f u g).Dim

abbrev Rings (j : Filtered.Product (Fin s) (Face (Size f u g))) := (ambient f u g).Rings (f j.1) j.2

theorem smooth (j : Filtered.Product (Fin s) (Face (Size f u g))) :
    ∃ P : Spread.Smooth K (Rings f u g j), P.logarithmic = ∅ := by
  have : Algebra.IsStandardSmooth K (Rings f u g j) :=
    standard (Proj.standard K p 𝒜 u g) (projective f u g) f
      (adapted_exists (Proj.standard K p 𝒜 u g) f).choose_spec j.1 j.2
  exact SmoothProj.ordinary

variable (A : Cartan.Index (Fin s)) (hr : Filtered.Reflexive A) (ho : Filtered.Later A)
  (b : ∀ {i j}, A.below i j → (Y j ⟶ Y i)) (hb : ∀ {i j} (e : A.below i j), b e ≫ f i = f j)

/-- The only compatibility asks that the arrows of the diagram
commute with the embeddings into the common ambient scheme. -/
def embedded : Filtered.Embedded (K := K) A (Rings f u g) where
  refl := hr
  later := ho
  space i := (ambient f u g).space (f i)
  quotient i := (ambient f u g).quotient (f i) (Proj.quotient K (projective f u g).new)
  localized i := (ambient f u g).localized (f i) (Proj.localized K (projective f u g).new)
  smooth := smooth f u g
  restriction {i j} e := ⟨(ambient f u g).map (f i) (f j) (b e) (hb e),
    (ambient f u g).coordinates (f i) (f j) (b e) (hb e)⟩

theorem diagram_map {i j : Fin s} (e : A.below i j) (a : Face (Size f u g)) :
    Spec.map (CommRingCat.ofHom ((embedded f u g A hr ho b hb).map e a).toRingHom) ≫
      ((ambient f u g).pullback (f i)).inc a = ((ambient f u g).pullback (f j)).inc a ≫ b e := by
  let T := embedded f u g A hr ho b hb
  have h : T.map e a = (ambient f u g).map (f i) (f j) (b e) (hb e) a :=
    Filtered.equal (T.space i) (T.quotient i) _ _ (fun c =>
      (T.ratios e a c).trans ((ambient f u g).coordinates (f i) (f j) (b e) (hb e) a c).symm)
  rw [h]
  exact (ambient f u g).natural_map (f i) (f j) (b e) (hb e) a

theorem ordinary : Coframe.Ordinary (embedded f u g A hr ho b hb).components.family :=
  fun j => (smooth f u g j).choose_spec

theorem geometric {n : ℕ} {D : Calculus K (Fin n)} (hd : Spread.Commuting D) :
    Mixed.Origin ((embedded f u g A hr ho b hb).components.family.connection hd) :=
  (embedded f u g A hr ho b hb).origin hd

section Intrinsic

open scoped Classical
attribute [local instance] Coframe.termsModule

variable {k : Type} [Field k] [CharZero K] [Algebra k K] {n : ℕ}
    (Q : Coframe.Coordinates k K (Fin n))

theorem intrinsic : Mixed.Origin ((ordinary f u g A hr ho b hb).connection Q) :=
  (ordinary f u g A hr ho b hb).origin Q (geometric f u g A hr ho b hb Q.commuting)

end Intrinsic

end SharpPeriods.SmoothProj.Closed
