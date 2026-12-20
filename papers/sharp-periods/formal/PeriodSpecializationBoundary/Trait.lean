module

public import PeriodSpecializationBoundary.Puncture
public import PeriodSpecializationTraits.Theorem

@[expose] public section

/-!
# Regular singularity at the chosen place of the algebraic curve
-/

namespace SharpPeriods.SpecializationBoundary

open FormalConnection SharpPeriods.Lattice Nearby SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Generic sections in the chosen algebraic frame
-/

section Map

variable {A L : Type} [CommRing A] [Algebra ℂ A] [Field L] [Algebra ℂ L] [Algebra A L]
  {g : A} {P : Differential (Open g)} [Module A P.sections] [IsScalarTower A (Open g) P.sections]
  {n r : ℕ} {S : Forms (Open g) n r} (M : Model P S)
  (f : Open g →ₐ[ℂ] L) (hf : ∀ a, f (algebraMap A (Open g) a) = algebraMap A L a)

def value : P.sections →ₗ[A] Row L r where
  toFun x := f ∘ M.encode.symm x
  map_add' x y := by ext; simp
  map_smul' c x := by
    ext i
    change f (M.encode.symm (c • x) i) = c • f (M.encode.symm x i)
    rw [← IsScalarTower.algebraMap_smul (Open g),map_smul,Pi.smul_apply,smul_eq_mul,map_mul,hf,Algebra.smul_def]

theorem value_encode (x : Row (Open g) r) : value M f hf (M.encode x) = f ∘ x := by
  change f ∘ M.encode.symm (M.encode x) = _
  rw [LinearEquiv.symm_apply_apply]

variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R L] [IsFractionRing R L] {t : R}

theorem value_full (ht : Irreducible t) : Full t (spread R (value M f hf) ⊤) := by
  apply full_of_span _ ht
  apply top_unique
  rw [← (Pi.basisFun L (Fin r)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  let u : Row (Open g) r := Pi.single j 1
  have he : value M f hf (M.encode u) = (Pi.basisFun L (Fin r)) j := by
    rw [value_encode,Pi.basisFun_apply]
    ext i
    by_cases h : i = j <;> simp [u,h]
  rw [← he]
  exact spread_mem Submodule.mem_top

end Map

/-!
## The Euler derivative commutes with the map into the generic fiber
-/

section Diff

variable {R L : Type} [CommRing R] [Field L] [Algebra ℂ L] [Algebra R L]
  (T : CurveTest.Trait ℂ R L)

def velocity : Derivation ℂ L L where
  toFun := T.diff.op
  map_add' := map_add _
  map_smul' a x := by rw [Algebra.smul_def,T.diff.product,T.scalar,zero_mul,zero_add,Algebra.smul_def]; rfl
  map_one_eq_zero' := by change T.diff.op 1 = 0; simpa only [map_one] using T.scalar 1
  leibniz' x y := by
    change T.diff.op (x*y) = x*T.diff.op y + y*T.diff.op x
    rw [T.diff.product,add_comm,mul_comm (T.diff.op x)]

variable {A : Type} [CommRing A] [Algebra ℂ A] {g : A} (h : Coordinate g)
  (f : Open g →ₐ[ℂ] L) (hg : f (algebraMap A (Open g) g) = algebraMap R L T.t)

include hg in
theorem derivative (x : Open g) :
    T.diff.op (f x) = algebraMap R L T.t * f (h.away.derivative x) := by
  have he := h.away.chain f (velocity T) x
  change T.diff.op (f x) = T.diff.op (f (algebraMap A _ g)) * _ at he
  rwa [hg,T.parameter] at he

include hg in
theorem matrix {n r : ℕ} (S : Forms (Open g) n r) (i j : Fin r) :
    T.matrix S.u S.Y f.toRingHom i j = algebraMap R L T.t * f (S.matrix h.away.derivative i j) := by
  change ∑ k, T.diff.op (f (S.u k)) * f (S.Y k i j) = _
  simp only [derivative T h f hg,Forms.matrix,map_sum,map_mul,Finset.mul_sum,mul_assoc]

end Diff

/-!
## Identifying the actual curve pullback with the specialized Euler module
-/

section Trait

variable {A R L : Type} [CommRing A] [CommRing R] [Field L] [Algebra ℂ A] [Algebra ℂ R] [Algebra ℂ L]
  [Algebra R L] [IsScalarTower ℂ R L] [Algebra A R] [Algebra A L] [IsScalarTower A R L]
  {g : A} (h : Coordinate g) (T : CurveTest.Trait ℂ R L) (ht : algebraMap A R g = T.t)
  {P : Differential (Open g)} [Module A P.sections] [IsScalarTower A (Open g) P.sections]
  {n r : ℕ} {S : Forms (Open g) n r} (M : Model P S)
  (f : Open g →ₐ[ℂ] L) (hf : ∀ a, f (algebraMap A (Open g) a) = algebraMap A L a)

include ht in
theorem intertwines : Intertwines (onOpen h P) (T.pull S.u S.Y f.toRingHom) (value M f hf) where
  t := ht
  op x := by
    obtain ⟨y,rfl⟩ := M.encode.surjective x
    have he : algebraMap A L g = algebraMap R L T.t := by rw [IsScalarTower.algebraMap_apply A R,ht]
    have hg := (hf g).trans he
    change value M f hf (g • P.connection.apply h.away.derivative (M.encode y)) =
      T.operator (T.matrix S.u S.Y f.toRingHom) (value M f hf (M.encode y))
    rw [M.horizontal,map_smul,value_encode,value_encode]
    ext j
    change g • f (h.away.derivative (y j) + ∑ i, y i * S.matrix h.away.derivative i j) =
      T.diff.op (f (y j)) + ∑ i, f (y i) * T.matrix S.u S.Y f.toRingHom i j
    rw [Algebra.smul_def,he,map_add,mul_add,derivative T h f hg,map_sum,Finset.mul_sum]
    apply congrArg₂ (· + ·) rfl
    apply Finset.sum_congr rfl
    intro i _
    rw [matrix T h f hg,map_mul,mul_left_comm]

end Trait

/-!
## Regular singularity at the chosen place of the algebraic curve
-/

section At

open SpecializationTraits

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra ℂ R] [Algebra ℂ L] [Algebra R L] [IsScalarTower ℂ R L] [IsFractionRing R L]
  (T : CurveTest.Trait ℂ R L) (X : Chart ℂ R T.t)
  {n r : ℕ} {S : Forms (puncture T X) n r} {P : Differential (puncture T X)}

theorem at_trait (M : Model P S) (e : Across X.etale P) :
    Nearby.Regular (T.pull S.u S.Y (openMap T X).toRingHom) := by
  let h : Coordinate X.coordinate := X.etale
  let : Algebra X.A R := X.map.toRingHom.toAlgebra
  let : Algebra X.A L := (pull T X).toRingHom.toAlgebra
  have : IsScalarTower X.A R L := .of_algebraMap_eq fun _ => rfl
  let : Module X.A P.sections := Module.compHom P.sections (algebraMap X.A (puncture T X))
  have : IsScalarTower X.A (puncture T X) P.sections := .of_algebraMap_smul fun _ _ => rfl
  have := M.finite
  have hi := intertwines h T X.parameter M (openMap T X) (openMap_map T X)
  exact hi.regular (Specialization.residual T _) (value_full M _ _ T.prime) e.interval.some.regular

end At

end
end SharpPeriods.SpecializationBoundary
