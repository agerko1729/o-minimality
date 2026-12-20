module

public import PeriodRationalEtale.Fiber
public import PeriodRationalFunctions.Theorem
public import PeriodSpecializationModules.Model

@[expose] public section

/-!
# Coefficients, uniqueness and fiber cardinality
-/

namespace SharpPeriods.RationalEtale

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## Interpolation in étale coordinates
-/

section eCoord

open scoped Classical
open RationalFunctions
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (t : Fin n → R)
abbrev read := (MvPolynomial.aeval t : Poly n →ₐ[ℂ] R)
def coords (x : Pt R) : V n := x ∘ t
theorem value (x : Pt R) (p : Poly n) : x (read t p) = MvPolynomial.eval (coords t x) p :=
  MvPolynomial.comp_aeval_apply _ _ _

abbrev Above (v : V n) := {x : Pt R // coords t x = v}

def identify (v : V n) :
    letI := (read t).toRingHom.toAlgebra
    letI := (MvPolynomial.eval v).toAlgebra
    Above t v ≃ Points (Poly n) R := by
  let _ := (read t).toRingHom.toAlgebra
  let _ := (MvPolynomial.eval v).toAlgebra
  let a (x : Above t v) : Points (Poly n) R := { x.val.toRingHom with
    commutes' p := by
      change x.val (read t p) = MvPolynomial.eval v p
      rw [value,x.property] }
  let b (x : Points (Poly n) R) : Pt R := { x.toRingHom with
    commutes' c := by
      have he := x.commutes (MvPolynomial.C c)
      change x (read t (MvPolynomial.C c)) = MvPolynomial.eval v (MvPolynomial.C c) at he
      change x (algebraMap ℂ R c) = c
      simpa only [read,MvPolynomial.aeval_C,MvPolynomial.eval_C] using he }
  have hb (x : Points (Poly n) R) : coords t (b x) = v := by
    funext i
    have he := x.commutes (MvPolynomial.X i)
    change x (read t (MvPolynomial.X i)) = MvPolynomial.eval v (MvPolynomial.X i) at he
    change x (t i) = v i
    simpa only [read,MvPolynomial.aeval_X,MvPolynomial.eval_X] using he
  exact ⟨a,fun x => ⟨b x,hb x⟩,fun _ => rfl,fun _ => rfl⟩

structure Table where
  m : ℕ
  b : Fin m → R
  H : Poly n
  ne : H ≠ 0
  finite : ∀ y : V n, Finite (Above t y)
  solve : ∀ y ∈ principal H, Bijective (fun (u : V m) (x : Above t y) => ∑ i, u i * x.val (b i))

theorem table (h : (read t).toRingHom.Etale) : Nonempty (Table t) := by
  let _ : Algebra (Poly n) R := (read t).toRingHom.toAlgebra
  have : Algebra.Etale (Poly n) R := RingHom.etale_algebraMap.mp h
  obtain ⟨B⟩ := basis (Poly n) R
  refine ⟨B.degree,B.elem,B.det,B.ne,fun y => ?_,fun y hy => ?_⟩
  · let _ : Algebra (Poly n) ℂ := (MvPolynomial.eval y).toAlgebra
    have := finite_points (Poly n) R
    exact Finite.of_injective _ (identify t y).injective
  let _ : Algebra (Poly n) ℂ := (MvPolynomial.eval y).toAlgebra
  exact (Equiv.arrowCongr (identify t y).symm (Equiv.refl ℂ)).bijective.comp (B.interpolate hy)

theorem model [Algebra.Smooth ℂ R] {d : Fin n → Derivation ℂ R R} (h : Variation.Coordinates t d) :
    Nonempty (Table t) := table t (SpecializationModules.etale h)

end eCoord

/-!
## Coefficients, uniqueness and fiber cardinality
-/

section eRead

open scoped Classical
open RationalFunctions
variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} {t : Fin n → R}

namespace Table
variable (T : Table t) (f : Pt R → ℂ)

def expansion (u : V T.m) (x : Pt R) := ∑ i, u i * x (T.b i)

def coeff (y : V n) : V T.m :=
  if h : y ∈ principal T.H then ((T.solve y h).2 (fun x => f x.val)).choose else 0

theorem represents {y : V n} (h : y ∈ principal T.H) (x : Pt R) (hx : coords t x = y) :
    T.expansion (T.coeff f y) x = f x := by
  rw [coeff,dite_eq_left h]
  exact congrFun ((T.solve y h).2 (fun x => f x.val)).choose_spec ⟨x,hx⟩

theorem unique {y : V n} (h : y ∈ principal T.H) {u : V T.m}
    (hu : ∀ x, coords t x = y → T.expansion u x = f x) : u = T.coeff f y :=
  (T.solve y h).1 (funext fun x => (hu x.val x.property).trans (T.represents f h x.val x.property).symm)

def matrix (y : V n) : Matrix (Above t y) (Fin T.m) ℂ := fun x i => x.val (T.b i)

theorem bijective {y : V n} (h : y ∈ principal T.H) : Bijective (T.matrix y).mulVecLin := by
  convert T.solve y h using 1
  funext u x
  change (∑ i, x.val (T.b i) * u i) = ∑ i, u i * x.val (T.b i)
  exact Finset.sum_congr rfl (fun i _ => mul_comm (x.val (T.b i)) (u i))

def enum {y : V n} (h : y ∈ principal T.H) : Fin T.m ≃ Above t y := by
  have := T.finite y
  let _ := Fintype.ofFinite (Above t y)
  refine Fintype.equivOfCardEq ?_
  simpa only [Module.finrank_pi] using (LinearEquiv.ofBijective _ (T.bijective h)).finrank_eq

def mat (x : Fin T.m → Pt R) : Matrix (Fin T.m) (Fin T.m) ℂ := fun i j => x i (T.b j)

theorem det {y : V n} (h : y ∈ principal T.H) : (T.mat (fun i => (T.enum h i).val)).det ≠ 0 := by
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro u v he
  apply (T.bijective h).1
  funext x
  obtain ⟨i,rfl⟩ := (T.enum h).surjective x
  exact congrFun he i
end Table

structure Claims : Prop where
  generic : ∀ (A B : Type) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
    [Algebra.FiniteType A B] [Algebra.FormallyUnramified A B], Nonempty (Basis A B)
  projection : ∀ (B : Type) [CommRing B] [Algebra ℂ B] (k : ℕ) (u : Fin k → B),
    (read u).toRingHom.Etale → Nonempty (Table u)
  smooth : ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (k : ℕ)
    (u : Fin k → B) (d : Fin k → Derivation ℂ B B), Variation.Coordinates u d → Nonempty (Table u)

theorem verified : Claims := ⟨fun A B _ _ _ _ _ _ => basis A B,@table,fun _ _ _ _ _ u _ h => model u h⟩

end eRead

end
end SharpPeriods.RationalEtale
