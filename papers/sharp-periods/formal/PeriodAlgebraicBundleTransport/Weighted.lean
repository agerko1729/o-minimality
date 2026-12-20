module

public import PeriodAlgebraicBundleTransport.Forms
public import PeriodVariation.Direction

@[expose] public section

/-! # Weighting absolute differential forms and evaluating their leading terms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleRelative AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleStokes DeRham
namespace Weighted
variable {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L] (c : R →ₐ[ℂ] L)
abbrev Ω (R : Type) [CommRing R] [Algebra ℂ R] := AlgebraicBundleRelative.Forms ℂ R
abbrev toForm : Ω R →ₗ[ℂ] Ω L := (SmoothDescent.pull c).f
def lift (a : L) : Ω R →ₗ[ℂ] Ω L := (mult ℂ L a).comp (toForm c)
def dx (a : R) : Ω R →ₗ[ℂ] Ω R := (wedge' R a).restrictScalars ℂ
theorem product (a : L) (v : Ω R) :
    differential ℂ L (lift c a v) = lift c a (differential ℂ R v) + dx a (toForm c v) := by
  funext k;cases k with
  | zero =>
    change 0 = a • pull c 0 0 + 0
    rw [map_zero,smul_zero,add_zero]
  | succ k =>
    change d ℂ L k (a • pull c k (v k)) = a • pull c (k+1) (d ℂ R k (v k)) + wedge ℂ a k (pull c k (v k))
    rw [leibniz,pull_d]
theorem insert (b : R) (v : Ω R) : toForm c (dx b v) = dx (c b) (toForm c v) := by
  funext k;cases k with
  | zero => exact map_zero (pull c 0)
  | succ k => exact Homotopy.pull_wedge c b (v k)

variable {k : ℕ} (T : Sample ℂ L ℂ k)
def at' : Ω L →+ ℂ := T.read.comp (Pi.evalAddMonoidHom _ k)
theorem scale (a : L) (w : Ω L) : at' T (a • w) = T.point a * at' T w := T.read_scale a _
theorem complex (e : ∀ b,T.point (algebraMap ℂ L b)=b) (a : ℂ) (w : Ω L) : at' T (a • w) = a * at' T w := by
  rw [← IsScalarTower.algebraMap_smul L,scale,e]
theorem natural (w : Ω R) : at' T (toForm c w) = at' (T.comp c) w := T.natural c _
theorem lifted (a : L) (w : Ω R) : at' T (lift c a w) = T.point a * at' (T.comp c) w :=
  (scale T a (toForm c w)).trans (congrArg _ (natural c T w))

theorem front (a t : L) (u : ℂ) (h : T.tangent a = u • T.tangent t) (w : Ω L) :
    at' T (dx a w) = u * at' T (dx t w) := by
  cases k with
  | zero => change T.read 0 = _ * T.read 0;rw [map_zero,mul_zero]
  | succ k => exact Variation.front_scale T t h (w k)
theorem double (a b t : L) (u v : ℂ) (hu : T.tangent a = u • T.tangent t)
    (hv : T.tangent b = v • T.tangent t) (w : Ω L) : at' T (dx a (dx b w)) = 0 := by
  have swap : dx t (dx b w) = -dx b (dx t w) := by
    funext j
    cases j with
    | zero => exact neg_zero.symm
    | succ j =>
      cases j with
      | zero => change wedge ℂ t _ 0 = -wedge ℂ b _ 0;rw [map_zero,map_zero,neg_zero]
      | succ j => exact Variation.pair_raise ℂ (j+1) t b (w j)
  have sq : dx t (dx t w) = 0 := by
    funext j
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => exact map_zero (wedge ℂ t 0)
      | succ j => exact DeRham.basic_square t (w j)
  rw [front T a t u hu,swap,map_neg (at' T),front T b t v hv,sq,map_zero,mul_zero,neg_zero,mul_zero]
end Weighted

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Vanishing of the horizontal differential on every analytic path through the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleRelative AlgebraicBundleGM AlgebraicBundleLine AlgebraicBundleStokes DeRham
namespace Weighted
variable {R L : Type} [CommRing R] [Algebra ℂ R] [CommRing L] [Algebra ℂ L] (c : R →ₐ[ℂ] L)
theorem scales (b : R) (v : Ω R) : toForm c (b • v) = c b • toForm c v :=
  funext fun j => pull_smul c j b (v j)
theorem extract (x b : R) (v : Ω R) : dx x (b • v) = b • dx x v := map_smul (wedge' R x) _ _
variable {k r n : ℕ} (T : Sample ℂ L ℂ k) (t : Fin n → R) (a : Fin r → L) (u : Fin n → ℂ)
    (β : Fin n → Fin r → Fin r → R) (v : Fin r → Ω R) (b : Fin r → Fin n → Fin n → Ω R)
def top (j) := ∑ i,dx (t i) ((∑ h,β i j h • v h) + ∑ l,dx (t l) (b j i l))
def residual := ∑ j,(lift c (a j) (top t β v b j) + dx (a j) (toForm c (v j)))
def rate (j) := -(∑ h,∑ i,T.point (a h) * u i * T.point (c (β i h j)))
variable (τ : L) (hu : ∀i,T.tangent (c (t i)) = u i • T.tangent τ)
    (ha : ∀j,T.tangent (a j) = rate c T a u β j • T.tangent τ)
include hu in
theorem leading (j) :
    at' T (toForm c (top t β v b j)) =
      ∑ i,∑ h,u i * T.point (c (β i j h)) * at' T (dx τ (toForm c (v h))) := by
  have hv (i h) : at' T (toForm c (dx (t i) (β i j h • v h))) =
      u i * T.point (c (β i j h)) * at' T (dx τ (toForm c (v h))) := by
    rw [extract,scales,scale,insert,front T _ τ _ (hu i)];ring
  have h₀ (i l) : at' T (toForm c (dx (t i) (dx (t l) (b j i l)))) = 0 := by
    rw [insert,insert,double T _ _ τ _ _ (hu i) (hu l)]
  simp only [top,map_add,map_sum,hv,h₀,Finset.sum_const_zero,add_zero]
include hu ha in
theorem cancel : at' T (residual c t a β v b) = 0 := by
  have hr (j) : at' T (lift c (a j) (top t β v b j)) =
      ∑ h,∑ i,T.point (a j) * u i * T.point (c (β i j h)) * at' T (dx τ (toForm c (v h))) := by
    rw [show lift c _ _ = a j • toForm c (top t β v b j) from rfl,scale,leading c T t u β v b τ hu]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum,mul_assoc]
  unfold residual
  simp only [map_sum,map_add,Finset.sum_add_distrib,hr,front T _ τ _ (ha _),rate,neg_mul,Finset.sum_neg_distrib,Finset.sum_mul]
  rw [Finset.sum_comm,add_neg_cancel]
end Weighted

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## The horizontal and vertical signs in a total diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

namespace Forms
open Weighted
variable {A} (V : Forms A) (x : G.Node)
def vector (j : Fin A.r) : Ω (S.R x) := V.v j x
def rest (j : Fin A.r) (i l : Fin A.n) : Ω (S.R x) := G.sign x • V.u j i l x
def entry (i j h) := algebraMap K (S.R x) (matrix A i j h)
def first := top (t _ A.D) (entry (A := A) x) (V.vector x) (V.rest x)
theorem spread (z : Fin A.n → S.absolute.E) :
    (P A).sum z x = G.sign x • ∑ i,dx (t _ A.D i) (z i x) :=
  AlgebraicBundleGrid.expand_eq (S.localFamily A.D (S.smooth A.D)) S.abs.block.layers z x
theorem terms (j i) : coefficients A V.v j i x = ∑ h, entry (A := A) x i j h • V.vector x h := by
  unfold coefficients;rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun h _ => AlgebraicBundleGrid.act_eq
    (S.localFamily A.D (S.smooth A.D)) S.abs.block.layers (matrix A i j h) (V.v h) x
theorem node (j) : S.absolute.d (V.v j) x = G.sign x • V.first x j := by
  rw [V.eqn,spread]
  unfold first top; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change dx _ (coefficients A V.v j i x + (P A).sum (V.u j i) x) = _
  have hg : G.sign x • (∑ l,dx (t (S.R x) A.D l) (V.u j i l x)) =
      ∑ l,dx (t (S.R x) A.D l) (V.rest x j i l) := by
    have h' : G.sign x • (∑ l,dx (t (S.R x) A.D l) (V.u j i l x)) =
        ∑ l,G.sign x • dx (t (S.R x) A.D l) (V.u j i l x) := @Finset.smul_sum ℂ (Ω (S.R x)) _ _ _ _ _ _
    refine h'.trans ?_
    exact Finset.sum_congr rfl fun l _ => (map_smul (dx _) _ _).symm
  rw [terms,spread]
  exact congrArg (fun y => dx (t (S.R x) A.D i) ((∑ h,entry (A := A) x i j h • V.vector x h)+y)) hg
end Forms

end SharpPeriods.AlgebraicBundleTransport
