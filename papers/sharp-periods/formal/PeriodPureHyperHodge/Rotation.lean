module

public import PeriodPureHyperHodge.Scale
public import PeriodPureActions

@[expose] public section

/-! # Global rotations of a reciprocal quadratic cover -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperHodge
open PureCurve PureDouble PureHyperelliptic

variable {g : ℕ} (H : Data g)
abbrev cP := algebraMap ℂ P
abbrev cL := algebraMap ℂ L

/-- Multipliers of the two coordinates respecting the branch polynomial. -/
structure Rotation where
  z : ℂˣ
  a : ℂˣ
  relation : cP a * cP a * H.f = scale z H.f

namespace Rotation
variable {H} (M : Rotation H)

abbrev b := M.a * (M.z⁻¹)^(g+1)
abbrev factor : ℂ := (M.z:ℂ) / (M.a:ℂ)

theorem joint : cL M.a * cL M.a * incl H.f = stretch M.z (incl H.f) := by
  have h := congrArg incl M.relation
  rw [map_mul,map_mul,incl.commutes] at h
  exact h.trans (DFunLike.congr_fun (west M.z) H.f)

theorem right : cP M.b * cP M.b * H.f = scale (↑M.z⁻¹:ℂ) H.f := by
  have r : Injective reverse := fun _ _ h => twist_injective 0 (congrArg (fun t => LaurentPolynomial.T 0 * t) h)
  apply r
  rw [map_mul,map_mul,reverse.commutes,←AlgHom.comp_apply reverse (scale _),east,
    AlgHom.comp_apply,←H.reciprocal,map_mul (stretch M.z),map_mul (stretch M.z),←M.joint,
    reciprocal_stretch,LaurentPolynomial.C_eq_algebraMap,b,Units.val_mul,Units.val_pow_eq_pow_val,map_mul]
  ring

def w := PureDouble.map _ _ (scale M.z) (cP M.a) M.relation
def e := PureDouble.map _ _ (scale (↑M.z⁻¹:ℂ)) (cP M.b) M.right
def j := PureDouble.map _ _ (stretch M.z) (cL M.a) M.joint

theorem wl : H.u.comp M.w = M.j.comp H.u := by
  apply PureDouble.hom_ext
  · intro z
    simp only [AlgHom.comp_apply,w,j,Data.u,map_c]
    exact congrArg (c _) (DFunLike.congr_fun (west _) z)
  simp only [AlgHom.comp_apply,w,j,Data.u,map_y,map_mul,map_c,map_one,one_mul]
  rw [incl.commutes]

theorem wr : H.v.comp M.e = M.j.comp H.v := by
  apply PureDouble.hom_ext
  · intro z
    simp only [AlgHom.comp_apply,e,j,Data.v,map_c]
    exact congrArg (c _) (DFunLike.congr_fun (east _) z)
  simp only [AlgHom.comp_apply,e,j,Data.v,map_y,map_mul,map_c]
  rw [reverse.commutes,reciprocal_stretch,LaurentPolynomial.C_eq_algebraMap,b,Units.val_mul,
    Units.val_pow_eq_pow_val,map_mul,map_mul,map_mul]
  ring

def maps : PureActions.Maps H.u H.v H.u H.v := ⟨M.w,M.e,M.j,M.wl,M.wr⟩


abbrev character (n : ℕ) := (M.z:ℂ)^(n+1) / (M.a:ℂ)

theorem form (x) : H.B.coeff (DeRham.pull M.w 1 x) = c H.f (cP M.factor) * M.w (H.B.coeff x) :=
  H.branch.transition H.branch (scale M.z) _ M.relation (M.a.isUnit.map cP) _ (fun x => by
    rw [←map_mul,show M.factor * (M.a:ℂ) = (M.z:ℂ) from div_mul_cancel₀ _ (Units.ne_zero M.a)]
    exact chain M.z x) x

theorem eigen (x) (n : ℕ) : (H.B.coeff (DeRham.pull M.w 1 x)).re.coeff n =
    M.character n * (H.B.coeff x).re.coeff n := by
  rw [form,w,map_eq,QuadraticAlgebra.re_mul,c_re,c_im,mul_zero,zero_mul,add_zero]
  change (Polynomial.C _ * scale _ _).coeff n = _
  rw [Polynomial.coeff_C_mul,coefficient,character,pow_succ,factor]
  ring

end Rotation
end SharpPeriods.PureHyperHodge
