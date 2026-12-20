module

public import PeriodCurveTest.ArcField
public import PeriodCurveTest.Uniformizer
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-!
# The closed point on an algebraic curve underlying any algebraic meromorphic arc
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.CurveTest

open scoped BigOperators
open SharpPeriods.Lattice

open scoped DiscGerm
open DiscGerm IntermediateField

namespace DiscGerm

def integers : ValuationSubring K where
  toSubring := inc.range
  mem_or_inv_mem' := (ValuationRing.iff_isInteger_or_isInteger O K).mp inferInstance

theorem extract {R : Type} [CommRing R] [Algebra ℂ R] (a : R →+* K)
    (ha : ∀ x, a x ∈ integers) (hc : ∀ z, a (algebraMap ℂ R z) = algebraMap ℂ K z) :
    ∃ φ : R →ₐ[ℂ] O, ∀ x, inc (φ x) = a x := by
  choose g hg using ha
  have hi : Function.Injective inc := IsFractionRing.injective O K
  let φ : R →ₐ[ℂ] O :=
    { toFun := g
      map_zero' := hi (by rw [hg,map_zero,map_zero])
      map_one' := hi (by rw [hg,map_one,map_one])
      map_mul' x y := hi (by rw [hg,map_mul,map_mul,hg,hg])
      map_add' x y := hi (by rw [hg,map_add,map_add,hg,hg])
      commutes' z := hi (by rw [hg,hc];exact scalar z) }
  exact ⟨φ,hg⟩

end DiscGerm

namespace Arc

variable {A : Type} [CommRing A] [Algebra ℂ A] {c : ℝ} (γ : Arc A c)

/-- The function field and its place in the field of convergent
Laurent germs. The chosen parameter maps to the disc coordinate. -/
structure Place where
  R : Type
  L : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [field : Field L]
  [scalar : Algebra ℂ R]
  [complex : Algebra ℂ L]
  [embed : Algebra R L]
  [tower : IsScalarTower ℂ R L]
  [fraction : IsFractionRing R L]
  T : Trait ℂ R L
  f : A →ₐ[ℂ] L
  V : Expansion T
  value : ∀ a, V.field (f a) = γ.germ a

attribute [instance] Place.ring Place.domain Place.dvr Place.field Place.scalar Place.complex
  Place.embed Place.tower Place.fraction

theorem place [Algebra.FiniteType ℂ A] : Nonempty γ.Place := by
  obtain ⟨L,hL,hγ⟩ := γ.field
  have := hL
  let w := algebraMap (↥L) K
  let S := integers.comap w
  have hs (x : L) : x ∈ S ↔ ∃ y : O, inc y = w x := Iff.rfl
  have hz (z : ℂ) : algebraMap ℂ L z ∈ S := ⟨HolomorphicGerm.constant z,(scalar z).symm⟩
  let : Algebra ℂ S := ((algebraMap ℂ L).codRestrict S.toSubring hz).toAlgebra
  let : IsScalarTower ℂ S L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨φ,hφ⟩ := extract (w.comp (algebraMap S L)) (fun x => x.property) (fun _ => rfl)
  change ∀ x : S, inc (φ x) = w (x:L) at hφ
  let : IsLocalHom φ := ⟨fun x hx => by
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hx
    have he : w (x:L) * inc b = 1 := by rw [← hφ,← map_mul,hb,map_one]
    have hn : (x:L) ≠ 0 := fun h => zero_ne_one (by rwa [h,map_zero,zero_mul] at he)
    have hu : (x:L)⁻¹ ∈ S := (hs _).mpr ⟨b,by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right he⟩
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,hu⟩,Subtype.ext (mul_inv_cancel₀ hn)⟩⟩
  let x : L := algebraMap ground L (variableOf (k := ℂ) (inc X))
  let t : S := ⟨x,⟨X,rfl⟩⟩
  have he : φ t = X := IsFractionRing.injective O K (hφ t)
  have ht : Irreducible t := Irreducible.of_map (f := φ) (by rw [he];exact prime)
  let C := (normalize ht.ne_zero ht.not_isUnit (finite_inside _ L (algebraMap S L t) rfl)).some
  let : IsDiscreteValuationRing S := C.dvr
  obtain ⟨T,hT⟩ := C.trait (L := ↥L) ht
  let V : Expansion T := ⟨φ,by rw [hT,he]⟩
  have hv : V.field = w := IsFractionRing.ringHom_ext (A := ↥S) fun y => (V.regular y).trans (hφ y)
  let f : A →ₐ[ℂ] L := { γ.germ.toRingHom.codRestrict L.toSubfield hγ with
    commutes' := fun z => Subtype.ext (γ.germ.commutes z) }
  refine ⟨{ R := S, L := L, T := T, V := V, f := f, value := fun y => ?_ }⟩
  rw [hv]
  rfl

end Arc

end SharpPeriods.CurveTest
