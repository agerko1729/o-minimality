module

public import PeriodSmoothCover.Jets
public import PeriodSpecializationEtale.Frame

@[expose] public section

/-!
# The square coordinate map on the principal Jacobian open is étale
-/

noncomputable section

open Set Filter Function MvPolynomial
open scoped Classical Topology SharpPeriods.AffineRings

namespace SharpPeriods.SmoothCover

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}

open SpecializationEtale (Frame)
open KaehlerDifferential (D)

def coeff (F : Frame ℂ A (Fin n)) (t : Fin n → A) : Matrix (Fin n) (Fin n) A :=
  fun i j => F.dual i (t j)

def replace (F : Frame ℂ A (Fin n)) (t : Fin n → A) (h : IsUnit (coeff F t).det) : Frame ℂ A (Fin n) where
  u := t
  basis := F.basis.map (Matrix.toLinearEquiv F.basis _ h)
  exact' i := by
    rw [Module.Basis.map_apply,Matrix.toLinearEquiv_apply,Matrix.toLin_self]
    exact F.basis.sum_repr (D ℂ A (t i))

theorem etale [Algebra.Smooth ℂ A] (F : Frame ℂ A (Fin n)) : (aeval F.u : Poly n →ₐ[ℂ] A).toRingHom.Etale :=
  SpecializationModules.etale (d := F.dual) ⟨fun i j => by simp [F.acts],F.span⟩

theorem shift [Algebra.Smooth ℂ A] (F : Frame ℂ A (Fin n)) (a : Vec n) :
    (aeval (fun j => F.u j - algebraMap ℂ A (a j)) : Poly n →ₐ[ℂ] A).toRingHom.Etale := by
  let G : Frame ℂ A (Fin n) :=
    ⟨fun j => F.u j - algebraMap ℂ A (a j),F.basis,fun i => by simp [F.exact']⟩
  exact etale G

abbrev away (a : A) := IsScalarTower.toAlgHom ℂ A (Localization.Away a)
theorem away_etale (a : A) : (away a).toRingHom.Etale :=
  RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway a)

namespace Square
variable (P : Fin n → Poly n)
abbrev det := (AlgebraicChart.jacobian P).det
abbrev R := Localization.Away (det P)
abbrev map := away (det P)

instance smooth : Algebra.Smooth ℂ (R P) := Frame.smooth (map P) (away_etale _)
def axes := (Frame.space ℂ (Fin n)).transport (map P) (away_etale _)

theorem partial_eq (i : Fin n) (x : Poly n) : (axes P).dual i (map P x) = map P (pderiv i x) := by
  let g : Poly n →ₗ[Poly n] R P := Algebra.linearMap _ _
  have h : ((axes P).dual i).compAlgebraMap (Poly n) = g.compDer (pderiv i) := by
    apply derivation_ext
    intro j
    change (axes P).dual i ((axes P).u j) = map P (pderiv i (X j))
    simp [(axes P).acts,pderiv_X,Pi.single_apply,eq_comm]
  exact DFunLike.congr_fun h x

def value (i) := map P (P i)
abbrev coord : Poly n →ₐ[ℂ] R P := aeval (value P)

theorem exact_det : IsUnit (coeff (axes P) (value P)).det := by
  have he : coeff (axes P) (value P) =
      ((map P).toRingHom.mapMatrix (AlgebraicChart.jacobian P)).transpose :=
    Matrix.ext fun i j => partial_eq P i (P j)
  rw [he,Matrix.det_transpose,← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (det P)

theorem etale : (coord P).toRingHom.Etale :=
  SmoothCover.etale (replace (axes P) (value P) (exact_det P))

end Square

end SharpPeriods.SmoothCover
