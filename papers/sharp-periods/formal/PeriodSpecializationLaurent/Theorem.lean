module

public import PeriodSpecializationLaurent.Parts

@[expose] public section

/-!
# Regular functions on smooth affine coordinate charts
-/

namespace SharpPeriods.SpecializationLaurent

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode AlgebraicBundleForms AlgebraicBundleRelative

set_option autoImplicit false

noncomputable section

/-!
## Constructing Weyl operators on a surjective image
-/

section lTransport

variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {n : ℕ}
  (P : Weyl K n M) (f : M →ₗ[K] N) (hs : Surjective f)
  (x d : Fin n → Module.End K N)
  (hx : ∀ i v,x i (f v) = f (P.x i v)) (hd : ∀ i v,d i (f v) = f (P.d i v))

def image : Weyl K n N where
  x := x
  d := d
  xx i j := LinearMap.ext fun w => by
    obtain ⟨v,rfl⟩ := hs w
    rw [Module.End.mul_apply,Module.End.mul_apply,hx,hx,hx,hx,← Module.End.mul_apply,← Module.End.mul_apply,(P.xx i j).eq]
  dd i j := LinearMap.ext fun w => by
    obtain ⟨v,rfl⟩ := hs w
    rw [Module.End.mul_apply,Module.End.mul_apply,hd,hd,hd,hd,← Module.End.mul_apply,← Module.End.mul_apply,(P.dd i j).eq]
  dx i j := LinearMap.ext fun w => by
    obtain ⟨v,rfl⟩ := hs w
    change d i (x j (f v)) - x j (d i (f v)) = _
    rw [hx,hd,hd,hx,← map_sub,P.dx_apply]
    split <;> simp_all

end lTransport

/-!
## Arithmeticity and holonomicity of graph principal parts
-/

section lGraph

variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))

open WeylExtension
variable (g : R)

def x : Fin (n+1) → Module.End ℂ (Coeff R) := Fin.cons (scalar g - down ℂ R) (scalar ∘ D.x)
def d : Fin (n+1) → Module.End ℂ (Coeff R) := Fin.cons (up ℂ R)
  (fun i => lift (D.component i).toLinearMap + up ℂ R * scalar (-(D.component i) g))

theorem hx (i : Fin (n+1)) (v : L R) : x D g i (parts v) = parts ((ordinary (frame D g)).x i v) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change scalar g (parts v) - down ℂ R (parts v) = parts ((LaurentPolynomial.T 1 + LaurentPolynomial.C g)*v)
    rw [add_mul,map_add,lower,mult,sub_eq_add_neg,add_comm]
  exact (mult _ _).symm

theorem hd (i : Fin (n+1)) (v : L R) : d D g i (parts v) = parts ((ordinary (frame D g)).d i v) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change up ℂ R (parts v) = parts (operator 0 1 v)
    rw [derive,show (0 : Derivation ℂ R R).toLinearMap = 0 from rfl,map_zero,LinearMap.zero_apply,
      zero_add,scalar,show Polynomials.mult ℂ (1:R) = (1 : Module.End ℂ R) from LinearMap.ext (one_mul),map_one]
    rfl
  exact (derive _ _ v).symm

def graph := image (ordinary (frame D g)) parts surjective (x D g) (d D g) (hx D g) (hd D g)

theorem horizontal : AlgebraicBundlePush.Linear (ordinary (frame D g)) (graph D g) parts := by
  rintro (i|i)
  · exact hx D g i
  exact hd D g i

theorem arithmetic [Algebra.Smooth ℂ R] : Regular (graph D g) :=
  (punctured D g).image parts (horizontal _ _) surjective

end lGraph

/-!
## Regular functions on smooth affine coordinate charts
-/

section lClaims

local instance : Uncountable ℂ := Complex.ofReal_injective.uncountable
variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] {n : ℕ}
  (D : Coframe.Coordinates ℂ R (Fin n)) (g : R)

def canonical : SpecializationCanonical.KM (graph D g) :=
  (SpecializationCanonical.exists_filtration (arithmetic D g).holonomic (arithmetic D g).criterion).some

structure Claims : Prop where
  origin : SpecializationOrigin.Claims
  scalar : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R]
    {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n)) (g : R),
    Regular (ordinary D) ∧ Regular (graph D g) ∧
      ∀ a, Regular (SpecializationGrades.piece (canonical D g) a)

theorem verified : Claims where
  origin := SpecializationOrigin.verified
  scalar D g := ⟨regular D,arithmetic D g,SpecializationGrades.arithmetic _ (arithmetic D g)⟩

end lClaims

end
end SharpPeriods.SpecializationLaurent
