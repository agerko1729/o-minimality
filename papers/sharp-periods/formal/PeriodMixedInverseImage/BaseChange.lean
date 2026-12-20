module

public import PeriodMixedInverseImage.Comparison

@[expose] public section

/-!
# An algebraic presentation of any smooth principal divisor
-/

namespace SharpPeriods.MixedInverseImage

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Canonical comparisons for the pulled-back algebraic pair
-/

section i0canon

open scoped AlgebraicGeometry Schemes
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom] (P : Pair Y) (f : X ⟶ Y)
  [LocallyOfFiniteType (Schemes.pull P.p f).hom] [CompactSpace (Schemes.pull P.p f).left]

def Stable := RelativeBetti.Local.Stable (RelativeBetti.family (Schemes.pr₂ P.p f) (Schemes.pullMap P.p f P.i))

variable (h : Stable P f)

def change : Pair X where
  X := Schemes.pull P.p f
  Y := Schemes.pull (P.i ≫ P.p) f
  p := Schemes.pr₂ P.p f
  i := Schemes.pullMap P.p f P.i
  degree := P.degree
  stable := h

def matching : GeometricComparison.Compatible P (change P f h) f where
  toCycle := GeometricStrata.lin P.p P.i P.degree f
  along γ _ _ t := (Schemes.base_travels P.p P.i P.degree f γ _ _).mp t

def Canonical (a b : ℤ) :=
  Integral (matching P f h) ∧
    Comparison (matching P f h) (GeometricGlobal.image P a) (GeometricGlobal.image (change P f h) b)

theorem canonical (a b : ℤ) : Canonical P f h a b :=
  ⟨fun x => natural P.p P.i P.degree f x,global (matching P f h) a b⟩

end i0canon

/-!
## An algebraic presentation of any smooth principal divisor
-/

section i0div

open scoped AlgebraicGeometry Schemes
open TransverseSpecialization FreeConnection
variable {Y : Schemes.Space} [Smooth Y.hom] (V : Op Y) {S : Type} [CommRing S] [Algebra ℂ S]
  [Smooth (Schemes.affine S).hom] (p : Op.ring V →ₐ[ℂ] S)
local instance : Algebra ℂ (Op.ring (full S)) := (Op.chart (full S)).algebra
abbrev enter := Schemes.specMap p ≫ (Op.chart V).enter

omit [Smooth Y.hom] [Smooth (Schemes.affine S).hom] in
theorem within : (full S).val ≤ (enter V p).left ⁻¹ᵁ V.val := by
  intro x _
  change (V.property.fromSpec ((Schemes.specMap p).left x)) ∈ (V.val : Set Y.left)
  rw [←V.property.range_fromSpec]
  exact mem_range_self _

omit [Smooth Y.hom] in
theorem equation : ring (enter V p) (full S) V (within V p) = (fromRing (full S)).comp p := by
  ext a
  apply character (full S)
  intro x hx
  have hy : Schemes.along (enter V p) x = Op.point V ((read x).comp p) := by
    change x ≫ Schemes.specMap p ≫ (Op.chart V).enter = Schemes.specMap ((read x).comp p) ≫ (Op.chart V).enter
    rw [Schemes.spec_comp,FreeConnection.read,Schemes.spec_recover]
    exact (Category.assoc _ _ _).symm
  rw [ring_character]
  have he : Op.char V (x := Schemes.along (enter V p) x) (within V p hx) = (read x).comp p := by
    simp only [hy,Op.char_point]
  rw [he,←chars (full S) hx]
  rfl

theorem compose {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ C] {i : A →ₐ[ℂ] B} {g : A} (T : Divisor i g)
    (j : B →ₐ[ℂ] C) (hj : Bijective j) : Divisor (j.comp i) g := by
  refine ⟨hj.2.comp T.onto,?_,T.regular⟩
  rw [← T.kernel]
  ext v
  change j (i v) = 0 ↔ i v = 0
  exact map_eq_zero_iff _ hj.1

omit [Smooth Y.hom] in
theorem divisor {g : Op.ring V} (T : Divisor p g) : Divisor (ring (enter V p) (full S) V (within V p)) g := by
  rw [equation]
  exact compose T (fromRing (full S)) (fromRing_bijective (A := S))

end i0div

end
end SharpPeriods.MixedInverseImage
