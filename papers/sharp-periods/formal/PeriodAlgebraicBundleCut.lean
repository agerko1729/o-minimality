module

public import PeriodAlgebraicBundleCut.Fiber

@[expose] public section

/-! # Specializable algebraic frames -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleSheet
open scoped AffineRings
variable (S : Rings K G) (k : ℕ)

structure Ready where
  n : ℕ
  D : Coframe.Coordinates ℂ K (Fin n)
  free : Free S
  r : ℕ
  v : Fin r → S.H k
  basis : Basis S k v

variable {S k}
namespace Ready
variable [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)] (A : Ready S k) (u : Pt K)
def atPoint : Specialization S u k A.v := (specialize S u k A.v A.D A.free A.basis).some
abbrev row := (A.atPoint u).coordinates
abbrev value := (A.atPoint u).pairing
theorem read (b i) : A.row u b i = A.value u (A.v i) b := rfl
end Ready

theorem ready [IsDomain K] [Algebra.Smooth ℂ K] [∀i,Algebra.Smooth K (S.R i)]
    {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ) :
    ∃ a : K,a ≠ 0 ∧ ∀ (L : Type) [CommRing L] [Algebra ℂ L] [Algebra K L] [IsScalarTower ℂ K L]
      (b : K) [IsLocalization.Away b L],a ∣ b → Nonempty (Ready (tensor L S) k) := by
  obtain ⟨a,m,w,ha,hw⟩ := supported S D
  obtain ⟨p,r,v,hp,hv⟩ := degree S D k
  refine ⟨a*p,mul_ne_zero ha hp,?_⟩
  intro L _ _ _ _ b _ h
  let P := AlgebraicBundleResidue.Coordinates.localized D (Open.base L) (AlgebraicBundleResidue.Coordinates.away K L b)
  have h1 : IsUnit (algebraMap K L a) := IsLocalization.Away.isUnit_of_dvd b ((dvd_mul_right a p).trans h)
  have h2 : IsUnit (algebraMap K L p) := IsLocalization.Away.isUnit_of_dvd b ((dvd_mul_left p a).trans h)
  exact ⟨n,P,⟨m,_,(Open.extend L S b).basis hw h1⟩,r,_,(Open.degree L S b k).basis hv h2⟩

structure Claims : Prop where
  open' : ∀ (K : Type) [CommRing K] [Algebra ℂ K] [IsDomain K] [Algebra.Smooth ℂ K]
    (G : Diagram.Shape) (S : Rings K G) [∀i,Algebra.Smooth K (S.R i)]
    (n : ℕ) (_ : Coframe.Coordinates ℂ K (Fin n)) (k : ℕ),
    ∃ a : K,a ≠ 0 ∧ ∀ b,a ∣ b → Nonempty (Ready (tensor (_root_.Localization.Away b) S) k)
  fibers : ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K]
    (G : Diagram.Shape) (S : Rings K G) [∀i,Algebra.Smooth K (S.R i)]
    (k : ℕ) (A : Ready S k) (u : Pt K), Bijective ((A.atPoint u).row)
theorem verified : Claims where
  open' _ _ _ _ _ _ S _ _ D k := by
    obtain ⟨a,ha,hb⟩ := ready (S := S) D k
    exact ⟨a,ha,fun b he => hb _ b he⟩
  fibers _ _ _ _ _ _ _ _ A u := (A.atPoint u).bijective

end SharpPeriods.AlgebraicBundleCut
