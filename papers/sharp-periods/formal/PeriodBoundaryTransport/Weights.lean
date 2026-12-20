module

public import PeriodBoundaryMixed.Filtrations
public import PeriodBoundaryMixed.Theorem
public import PeriodBoundaryTransport.Transport

@[expose] public section

/-!
# The actual weight filtration in Deligne coordinates
-/

namespace SharpPeriods.BoundaryTransport

open Set Function Filter Topology Matrix AlgebraicGeometry AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Duality and the horizontal coordinates of relative cohomology
-/

section d9dot

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy GeometricPeriods
open MixedComparison (V)
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} (D : Image P)
variable (C : Chart D.M) {x : Schemes.Point X} (hx : x∈Op.locus C.U) (v : V P x)

theorem pairing (a : Dual D.M x) :
    D.identify.toDR x v a = (MixedFlags.basis D C hx).equivFun v ⬝ᵥ C.vector x a := by
  let b := MixedFlags.basis D C hx
  have h (i : Fin C.r) : D.identify.toDR x (b i) a = C.vector x a i := by
    simp only [b,MixedFlags.basis,Module.Basis.map_apply,LinearEquiv.apply_symm_apply,
      HodgeBundles.Map.Frame.basis_eq]
    rfl
  conv_lhs => rw [←b.sum_repr v]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,h,smul_eq_mul]
  rfl

theorem paired (t : P.cycles x) : D.identify.toDR x v (D.dual x t)=v t :=
  D.identify.pair x v (P.space.evaluation P.degree (RelativeBetti.finite_fibers P.p P.i P.degree) x t)

variable {r : ℕ} {N : Exponential.Mat r} (B : DiscTransport D.F N)

abbrev horizontal (z : ℂ) : (Fin r→ℂ) ≃ₗ[ℂ] V P (B.p z) := (D.identify.cover B).b z

theorem horizontal_eval (z : ℂ) (u w : Fin r→ℂ) :
    horizontal D B z u (cycleFrame D B z w)=u ⬝ᵥ w := by
  have h := paired D (horizontal D B z u) (cycleFrame D B z w)
  exact h.symm.trans ((congrArg (D.identify.toDR _ (horizontal D B z u))
    ((D.dual _).apply_symm_apply (B.b z w))).trans (D.identify.coframe_eval _ u w))

theorem cohomology {z : ℂ} (a : Path z (z+1)) (ha : upper a) (v : Fin r→ℂ) :
    forms P (project D B a ha) (horizontal D B z (v ᵥ* N)) = horizontal D B z v := by
  let γ := project D B a ha
  apply LinearMap.ext
  intro w
  obtain ⟨w,rfl⟩ := (cycles P γ).surjective w
  obtain ⟨u,rfl⟩ := (cycleFrame D B z).surjective w
  change horizontal D B z (v ᵥ* N) ((cycles P γ).symm ((cycles P γ) _))=_
  have h := (cycles P γ).symm_apply_apply (cycleFrame D B z u)
  have g := cycles_deck D B a ha u
  exact ((congrArg (horizontal D B z (v ᵥ* N)) h).trans (horizontal_eval _ _ _ _ _)).trans
    ((congrArg (horizontal D B z v) g).trans ((horizontal_eval _ _ _ _ _).trans (dotProduct_mulVec v N u))).symm

end d9dot

/-!
## Reading meromorphic subspaces in the flat frame
-/

section d9flat

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy GeometricPeriods
open MixedComparison (V)
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} (D : Image P)
open HodgeWeights (Flag)
open BoundarySpaces (Sub)
open Exponential (Mat)
variable {r : ℕ} {N : Mat r} (B : DiscTransport D.F N)
def flatSpace (W : Flag P) (z : ℂ) := (W (B.p z)).comap (horizontal D B z).toLinearMap

theorem constant {W : Flag P} (h : Hodge.Parallel P.germs (fun x v=>v∈W x))
    {z w : ℂ} (hz : 0<z.im) (hw : 0<w.im) : flatSpace D B W z=flatSpace D B W w := by
  ext v
  exact (D.identify.cover B).same ((D.identify.cover_flat B).parallel
    (fun _ e=>HodgeComparison.curve_continuous (B.analytic _ e)) h) hz hw v

theorem deck_mem {W : Flag P} (h : Hodge.Parallel P.germs (fun x v=>v∈W x))
    {z : ℂ} (hz : 0<z.im) (v:Fin r→ℂ) : v ᵥ* N ∈ flatSpace D B W z ↔ v∈flatSpace D B W z := by
  rw [←mulVec_transpose]
  exact (D.identify.cover B).invariant ((D.identify.cover_flat B).parallel
    (fun _ e=>HodgeComparison.curve_continuous (B.analytic _ e)) h) hz v

variable (C : Chart D.M) {c : ℝ} (A : Tube C.ring c) (Y : Disc.LogSolution (A.matrix C.t (C.matrix D.F)) c)
open AlgebraicBundle.Arc (logCoord left)
theorem coordinate {z : ℂ} (hz : 0<z.im) (v : V P ((transport C D.F A Y).p z)) :
    (horizontal D (transport C D.F A Y) z).symm v =
      BoundaryMixed.read D C (A.point (Complex.exp (logCoord c z))) v ᵥ* Y.Y (logCoord c z) := by
  let u := horizontal D (transport C D.F A Y) z
  let w := logCoord c z
  have h (t : Fin C.r→ℂ) : u.symm v ⬝ᵥ t =
      (BoundaryMixed.read D C (A.point (Complex.exp w)) v ᵥ* Y.Y w) ⬝ᵥ t := by
    have he := D.identify.coframe_eval (frame C D.F A Y w) (u.symm v) t
    change D.identify.toDR _ (u (u.symm v)) (frame C D.F A Y w t) = _ at he
    rw [u.apply_symm_apply] at he
    refine he.symm.trans ((pairing D C (Op.mem C.U _) v _).trans ?_)
    exact (congrArg (dotProduct (BoundaryMixed.read D C (A.point (Complex.exp w)) v))
      (coords C D.F A Y (left hz) t)).trans (dotProduct_mulVec _ _ _)
  exact (dotProductEquiv ℂ (Fin C.r)).injective (LinearMap.ext h)

theorem spatial {z : ℂ} (hz : 0<z.im) (W : Flag P) :
    flatSpace D (transport C D.F A Y) W z =
      (BoundaryMixed.atFiber D C (A.point (Complex.exp (logCoord c z))) W).map (Y.Y (logCoord c z)).vecMulLinear := by
  let u := horizontal D (transport C D.F A Y) z
  ext v
  constructor
  · intro hv
    exact ⟨_,⟨u v,hv,rfl⟩,(coordinate _ _ _ _ hz (u v)).symm.trans (u.symm_apply_apply v)⟩
  rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
  have e := (congrArg u (coordinate D C A Y hz t).symm).trans (u.apply_symm_apply t)
  exact (congrArg (·∈W ((transport C D.F A Y).p z)) e).mpr ht

theorem logs {w : ℂ} (h : w.re<c) : ∃z:ℂ,0<z.im ∧ logCoord c z=w := by
  let z := (w-c)/Exponential.turn
  have he : logCoord c z=w := by rw [logCoord,mul_div_cancel₀ _ Exponential.turn_ne_zero,add_sub_cancel]
  refine ⟨z,?_,he⟩
  rw [←he] at h
  have hp : 0<2*Real.pi*z.im := by simpa [logCoord,Exponential.turn,Complex.mul_re,Complex.mul_im] using h
  exact pos_of_mul_pos_right hp (by positivity)

end d9flat

/-!
## Invariant subspaces under the normalized logarithm and its exponential
-/

section d9stable

open scoped Classical Matrix.Norms.Operator
open Exponential (Mat)
open BoundarySpaces (Sub)
variable {r : ℕ} {W : Sub ℂ r}
def Preserves (W : Sub ℂ r) (A : Mat r) := ∀x∈W,x ᵥ* A∈W
namespace Preserves
variable {A : Mat r} (h : Preserves W A)
include h
theorem pow (n : ℕ) : Preserves W (A^n) := by
  intro x hx
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ,←vecMul_vecMul];exact h _ ih
theorem smul (a : ℂ) : Preserves W (a•A) := by
  intro x hx;rw [vecMul_smul];exact W.smul_mem _ (h x hx)
theorem poly (P : Polynomial ℂ) : Preserves W (Polynomial.aeval A P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x hx;rw [map_add,vecMul_add];exact W.add_mem (hp x hx) (hq x hx)
  | monomial n a =>
    rw [Polynomial.aeval_monomial,←Algebra.smul_def]
    exact (h.pow n).smul a

theorem power (z : ℂ) : Preserves W (BoundaryDisc.power A z) := by
  intro x hx
  have hu : Continuous (fun B:Mat r=>x ᵥ* B) := by fun_prop
  have hv := (NormedSpace.exp_series_hasSum_exp' (𝕂:=ℂ) (z•A)).tendsto_sum_nat
  apply W.closed_of_finiteDimensional.mem_of_tendsto (hu.continuousAt.tendsto.comp hv)
  refine .of_forall fun n=>?_
  rw [Function.comp_apply,vecMul_sum]
  exact W.sum_mem fun j _=>(((h.smul z).pow j).smul _) x hx

theorem fixes (z : ℂ) : W.map (BoundaryDisc.power A z).vecMulLinear=W := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩;exact h.power z _ hx
  intro x hx
  refine ⟨x ᵥ* BoundaryDisc.power A (-z),h.power (-z) _ hx,?_⟩
  change (x ᵥ* BoundaryDisc.power A (-z)) ᵥ* BoundaryDisc.power A z=x
  rw [vecMul_vecMul,BoundaryDisc.power_neg,vecMul_one]
end Preserves

theorem vec_product {r s : ℕ} {k : Type} [Field k] (P : Sub k r) (A : Matrix (Fin r) (Fin s) k)
    {t : ℕ} (B : Matrix (Fin s) (Fin t) k) :
    P.map (A*B).vecMulLinear=(P.map A.vecMulLinear).map B.vecMulLinear := by
  rw [←Submodule.map_comp]
  exact congrArg (fun f => P.map f) (LinearMap.ext fun x=>(vecMul_vecMul x A B).symm)

end d9stable

/-!
## The actual weight filtration in Deligne coordinates
-/

section d9untwist

open scoped Classical AlgebraicGeometry Schemes
open RelativeBetti.Monodromy GeometricPeriods
open MixedComparison (V)
open HodgeWeights (Flag)
open BoundarySpaces (Sub)
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} (D : PerversePeriods.Realization P d)
variable (C : Chart D.image.M) {c : ℝ} (A : Tube C.ring c)
  (Y : BoundaryMixed.Solution D C A.toGerm c)
abbrev pull := transport C D.image.F A Y
def carried (W : Flag P) := flatSpace D.image (pull D C A Y) W Complex.I

variable {e:ℕ} {he:0<e} {I : Set ℚ}
  (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I)
  {W : Flag P} (h : Hodge.Parallel P.germs (fun x v=>v∈W x)) (hs : BoundaryLattice.Separate I)

include h hs
theorem residue : Preserves (carried D C A Y W) Q.B := by
  have hd : Preserves (carried D C A Y W) Y.M := fun u hu=>
    (deck_mem D.image (pull D C A Y) h Hodge.i_upper u).mpr hu
  obtain ⟨p,hp⟩ := Q.polynomial hs
  rw [hp]
  exact (hd.pow e).poly p

theorem untwisted {z : ℂ} (hz : z∈BoundaryDisc.puncture (c/e)) :
    BoundaryMixed.actual D C A.toGerm Q W z=carried D C A Y W := by
  let w := (e:ℂ)*Complex.log z
  obtain ⟨t,ht,he'⟩ := logs (BoundaryDisc.upstairs he (BoundaryDisc.real_log hz))
  have hw : Complex.exp w=z^e := by rw [show w=(e:ℂ)*Complex.log z from rfl,Complex.exp_nat_mul,Complex.exp_log hz.1]
  have hr := (constant D.image (pull D C A Y) h Hodge.i_upper ht).trans (spatial D.image C A Y ht W)
  rw [he',show (e:ℂ)*Complex.log z=w from rfl,hw] at hr
  change (BoundaryMixed.atFiber D.image C (A.point (z^e)) W).map
    (Y.Y w * BoundaryDisc.power Q.B (-Complex.log z)).vecMulLinear=_
  rw [vec_product,←hr]
  exact (residue D C A Y Q h hs).fixes _

theorem generic (hg : HodgeFlags.Step D.image W) :
    BoundaryMixed.formal D C A.toGerm Q W=BoundarySpaces.constantSpace (carried D C A Y W) := by
  apply ((BoundaryMixed.realizes_frame D C _ Q hg).eq_iff (BoundarySpaces.Realizes.constant _)).mpr
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz
  exact untwisted D C A Y Q h hs hz

theorem limit (hg : HodgeFlags.Step D.image W) :
    BoundaryMixed.limit D C A.toGerm Q W=carried D C A Y W := by
  rw [BoundaryMixed.limit,generic D C A Y Q h hs hg,BoundarySpaces.constant_limit]

end d9untwist

end
end SharpPeriods.BoundaryTransport
