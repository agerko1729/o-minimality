module

public import PeriodVariation.Coordinates
public import Mathlib.Algebra.Module.FinitePresentation
public import PeriodConnecting.Lifts
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Coefficients in a basis for an arbitrary Lie bracket -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization

variable {K Y : Type} [CommRing K] [Algebra ℂ K] [AddCommGroup Y] [Module K Y]
    {r : ℕ} (A : FormalConnection.Flat K Y) (e : Module.Basis (Fin r) K Y) (i j : Fin r)

def coeff : Derivation ℂ K K →ₗ[K] K where
  toFun τ := e.coord j (A.apply τ (e i))
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

variable (τ σ : Derivation ℂ K K)

theorem coeff_twice :
    e.coord j (A.apply τ (A.apply σ (e i))) = τ (coeff A e i j σ) + ∑ b,coeff A e i b σ * coeff A e b j τ := by
  have h := (basis_system A id e).twice τ σ i
  change A.apply τ (A.apply σ (e i)) = ∑ b,(τ (coeff A e i b σ) +
    ∑ c,coeff A e i c σ * coeff A e c b τ) • e b at h
  rw [h,map_sum]
  simp [Module.Basis.coord_apply,Finsupp.single_apply]

theorem coeff_bracket :
    coeff A e i j (Coordinates.commutator τ σ) = τ (coeff A e i j σ) + ∑ b,coeff A e i b σ * coeff A e b j τ -
      (σ (coeff A e i j τ) + ∑ b,coeff A e i b τ * coeff A e b j σ) := by
  change e.coord j (A.apply (Coordinates.commutator τ σ) (e i)) = _
  rw [A.bracket τ σ _ (fun _ => rfl),map_sub,coeff_twice,coeff_twice]

end SharpPeriods.Variation.Localization


end

/-! # Relations among vector fields after localization -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (S : Submonoid K) [IsLocalization S L]
    [Algebra.FiniteType ℂ K]

include S in
theorem denominator (σ : Derivation ℂ L L) :
    ∃ (s : S) (τ : Derivation ℂ K K), Related (IsScalarTower.toAlgHom ℂ K L) τ (algebraMap K L s • σ) := by
  let _ := Algebra.FiniteType.isNoetherianRing ℂ K
  let _ := Module.finitePresentation_of_finite K (KaehlerDifferential ℂ K)
  let g := (σ.compAlgebraMap K).liftKaehlerDifferential
  obtain ⟨f,s,h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule S (Algebra.linearMap K L) g
  refine ⟨s,f.compDer (KaehlerDifferential.D ℂ K),fun c => ?_⟩
  have he := DFunLike.congr_fun h (KaehlerDifferential.D ℂ K c)
  change algebraMap K L (f _) = (s:K) • g _ at he
  rw [Algebra.smul_def,show g _ = σ (algebraMap K L c) from (σ.compAlgebraMap K).liftKaehlerDifferential_comp_D c] at he
  exact he.symm

omit [Algebra ℂ L] [IsScalarTower ℂ K L] in
theorem torsion (τ : Derivation ℂ K K) (h : ∀ x, algebraMap K L (τ x) = 0) :
    ∃ s : S,(s:K) • τ = 0 := by
  let B := AffineRings.affine K
  choose s hs using fun i => (IsLocalization.map_eq_zero_iff S L _).mp (h (B.gen i))
  let a := ∏ i,s i
  have hv (i) : (a:K) * τ (B.gen i) = 0 := by
    rw [show a = (∏ j ∈ Finset.univ.erase i,s j) * s i from (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm]
    change _ * (s i:K) * τ (B.gen i) = 0
    rw [mul_assoc,hs,mul_zero]
  let D := (a:K) • τ
  refine ⟨a,Derivation.ext fun x => ?_⟩
  obtain ⟨u,rfl⟩ := B.onto x
  change D (B.π u) = 0
  induction u using MvPolynomial.induction_on with
  | C c => rw [show B.π (MvPolynomial.C c) = _ from B.π.commutes c,D.map_algebraMap]
  | add u v hu hv => rw [map_add,map_add,hu,hv,add_zero]
  | mul_X u i hu =>
    rw [map_mul,D.leibniz,hu,show D (B.π (MvPolynomial.X i)) = 0 from hv i,smul_zero,smul_zero,add_zero]

omit [Algebra ℂ L] [IsScalarTower ℂ K L] in
include S in
theorem detect {τ σ : Derivation ℂ K K} (h : ∀ c, algebraMap K L (τ c) = algebraMap K L (σ c))
    (v : Derivation ℂ K K →ₗ[K] K) : algebraMap K L (v τ) = algebraMap K L (v σ) := by
  obtain ⟨s,hs⟩ := torsion (L:=L) S (τ-σ) (fun c => by simp [h c])
  have he := congrArg (fun D => algebraMap K L (v D)) hs
  simp only [map_smul,smul_eq_mul,map_mul,map_sub,map_zero] at he
  exact sub_eq_zero.mp ((IsLocalization.map_units L s).mul_left_cancel (he.trans (mul_zero _).symm))

end SharpPeriods.Variation.Localization


end

/-! # Change of frame for the localized connection -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] (S : Submonoid K) [IsLocalization S L]
    [Algebra.FiniteType ℂ K] {l : ℕ} (d : Fin l → Derivation ℂ L L)

structure Lifted where
  s : Fin l → S
  τ : Fin l → Derivation ℂ K K
  law : ∀ i, Related (IsScalarTower.toAlgHom ℂ K L) (τ i) (algebraMap K L (s i) • d i)

theorem frame : Nonempty (Lifted S d) := by
  choose s τ h using fun i => denominator S (d i)
  exact ⟨⟨s,τ,h⟩⟩

namespace Lifted

variable {S d} (P : Lifted S d) (i j : Fin l)

def den := algebraMap K L (P.s i)

omit [IsLocalization S L] [Algebra.FiniteType ℂ K] in
theorem acts (a : K) : algebraMap K L (P.τ i a) = P.den i * d i (algebraMap K L a) := (P.law i a).symm

omit [Algebra.FiniteType ℂ K] in
theorem unit : IsUnit (P.den i) := IsLocalization.map_units _ _

def divide (v : Derivation ℂ K K →ₗ[K] K) : L :=
  (↑(P.unit i).unit⁻¹:L) * algebraMap K L (v (P.τ i))

omit [Algebra.FiniteType ℂ K] in
theorem scale (v : Derivation ℂ K K →ₗ[K] K) :
    algebraMap K L (v (P.τ i)) = P.den i * P.divide i v := by
  unfold divide
  rw [← mul_assoc,(P.unit i).mul_val_inv,one_mul]

variable {t : Fin l → L} (h : Coordinates t d)

omit [IsLocalization S L] [Algebra.FiniteType ℂ K] in
include h in
theorem field_bracket (a : K) :
    algebraMap K L (Coordinates.commutator (P.τ i) (P.τ j) a) =
      algebraMap K L (P.τ i (P.s j)) * d j (algebraMap K L a) -
      algebraMap K L (P.τ j (P.s i)) * d i (algebraMap K L a) := by
  change algebraMap K L (P.τ i (P.τ j a) - P.τ j (P.τ i a)) = _
  rw [map_sub,P.acts,P.acts,P.acts,P.acts,P.acts,P.acts]
  simp only [den,Derivation.leibniz,smul_eq_mul,h.commute i j]
  ring

include h in
theorem evaluate_bracket (v : Derivation ℂ K K →ₗ[K] K) :
    algebraMap K L (v (Coordinates.commutator (P.τ i) (P.τ j))) =
      P.den i * d i (P.den j) * P.divide j v - P.den j * d j (P.den i) * P.divide i v := by
  let r := ((P.s i:K)*(P.s j:K)) • Coordinates.commutator (P.τ i) (P.τ j)
  let s := ((P.s i:K)*P.τ i (P.s j)) • P.τ j - ((P.s j:K)*P.τ j (P.s i)) • P.τ i
  have he (a : K) : algebraMap K L (r a) = algebraMap K L (s a) := by
    simp only [r,s,Derivation.smul_apply,Derivation.sub_apply,smul_eq_mul,map_sub,map_mul,
      P.field_bracket i j h,P.acts,den]
    ring
  have he' := detect S he v
  simp only [r,s,map_sub,map_smul,smul_eq_mul,map_mul,P.scale,P.acts] at he'
  apply ((P.unit i).mul (P.unit j)).mul_left_cancel
  unfold den at he' ⊢
  rw [he']
  ring

end Lifted

end SharpPeriods.Variation.Localization


end

/-! # Local flatness without a cohomological base change isomorphism -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization.Lifted

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {S : Submonoid K} [IsLocalization S L]
    [Algebra.FiniteType ℂ K] {l : ℕ} {d : Fin l → Derivation ℂ L L}
    (P : Lifted S d) {Y : Type} [AddCommGroup Y] [Module K Y]
    {r : ℕ} (A : FormalConnection.Flat K Y) (e : Module.Basis (Fin r) K Y) (i j : Fin l) (a b : Fin r)

def matrix := P.divide i (coeff A e a b)

omit [Algebra.FiniteType ℂ K] in
theorem entry : algebraMap K L (coeff A e a b (P.τ i)) = P.den i * P.matrix A e i a b := P.scale i _

omit [Algebra.FiniteType ℂ K] in
theorem twice :
    algebraMap K L (P.τ i (coeff A e a b (P.τ j)) + ∑ c,coeff A e a c (P.τ j) * coeff A e c b (P.τ i)) =
      P.den i * d i (P.den j) * P.matrix A e j a b + P.den i * P.den j *
        (d i (P.matrix A e j a b) + ∑ c,P.matrix A e j a c * P.matrix A e i c b) := by
  have he : (∑ c,P.den j * P.matrix A e j a c * (P.den i * P.matrix A e i c b)) =
      P.den i * P.den j * ∑ c,P.matrix A e j a c * P.matrix A e i c b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [map_add,map_sum,map_mul,P.acts,P.entry,Derivation.leibniz,smul_eq_mul,he]
  ring

theorem curvature {t : Fin l → L} (h : Coordinates t d) : Variation.curvature d (P.matrix A e) := by
  intro i j a b
  have he := P.evaluate_bracket i j h (coeff A e a b)
  rw [coeff_bracket,map_sub,P.twice,P.twice] at he
  apply ((P.unit i).mul (P.unit j)).mul_left_cancel
  unfold matrix at he ⊢
  linear_combination he

variable {Z : Type} [AddCommGroup Z] [Module L Z] (G : FormalConnection.Flat L Z)
    (g : Y →ₛₗ[(IsScalarTower.toAlgHom ℂ K L).toRingHom] Z)
    (h : ∀ τ σ, Related (IsScalarTower.toAlgHom ℂ K L) τ σ → ∀ x, G.apply σ (g x) = g (A.apply τ x))

omit [Algebra.FiniteType ℂ K] in
include h in
theorem system : System G d (P.matrix A e) (g ∘ e) := by
  intro i a
  apply (P.unit i).smul_left_cancel.mp
  have he := h _ _ (P.law i) (e a)
  rw [map_smul,AddMonoidHom.smul_apply] at he
  refine he.trans ?_
  rw [← e.sum_repr (A.apply (P.τ i) (e a)),map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smulₛₗ,smul_smul]
  exact congrArg (fun c : L => c • g (e b)) (P.entry A e i a b)

end SharpPeriods.Variation.Localization.Lifted


end

/-! # Independence of the localized connection matrix -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN Set Filter Function SharpPeriods.Volumes SharpPeriods.AffineRings
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.FormalConnection
open SharpPeriods.Hartshorne SharpPeriods.Boxes SharpPeriods.Stokes.Description
open scoped Classical Topology
namespace SharpPeriods.Variation.Localization.Lifted

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    [Algebra K L] [IsScalarTower ℂ K L] {S : Submonoid K} [IsLocalization S L]
    [Algebra.FiniteType ℂ K] {l : ℕ} {d : Fin l → Derivation ℂ L L}
    (P Q : Lifted S d) {Y : Type} [AddCommGroup Y] [Module K Y]
    {r : ℕ} (A : FormalConnection.Flat K Y) (e : Module.Basis (Fin r) K Y)

theorem independent : P.matrix A e = Q.matrix A e := by
  funext i a b
  let τ := (Q.s i:K) • P.τ i
  let σ := (P.s i:K) • Q.τ i
  have he (x : K) : algebraMap K L (τ x) = algebraMap K L (σ x) := by
    simp only [τ,σ,Derivation.smul_apply,smul_eq_mul,map_mul,P.acts,Q.acts,den]
    ring
  have hm := detect S he (coeff A e a b)
  simp only [τ,σ,map_smul,smul_eq_mul,map_mul,P.entry,Q.entry] at hm
  apply ((P.unit i).mul (Q.unit i)).mul_left_cancel
  unfold den at hm ⊢
  linear_combination hm

end SharpPeriods.Variation.Localization.Lifted
