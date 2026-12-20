module

public import PeriodAlgebraicBundleTransport.Carrier
public import PeriodAlgebraicBundleTransport.Fiber

@[expose] public section

/-! # Realizing analytic coefficients as polynomial variables in the cochain calculation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleGM AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleCompare
open AlgebraicBundleRelative AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase
open Weighted DeRham Filter Cycles.Chains
open scoped Topology AffineRings
variable {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    {E : Emb R} {U : Set (Pt R)} {J : Emb B} {V : Set (Pt B)}

namespace Variables
open MvPolynomial
abbrev P (R : Type) [CommRing R] (r : ℕ) := MvPolynomial (Fin r) R
variable {r : ℕ} (E : Emb R) (f : E.Ambient → Fin r → ℂ)
def eval (p : P R r) (x : E.Ambient) :=
  ∑ d ∈ p.support,E.value (p.coeff d) x * ∏ i,f x i ^ d i
theorem smooth (p : P R r) (x : E.Ambient) (h : ∀ i,ContDiffAt ℝ 2 (fun y => f y i) x) :
    ContDiffAt ℝ 2 (eval E f p) x := by
  refine ContDiffAt.sum fun d _ => ((E.polynomial _).smooth.contDiffAt).mul ?_
  exact contDiffAt_prod (fun i _ => (h i).pow (d i))
def atPoint (x : Pt R) : P R r →+* ℂ := eval₂Hom x.toRingHom (f (E.store x))
theorem agrees (p : P R r) (x : Pt R) : eval E f p (E.store x) = atPoint E f x p := by
  change _ = eval₂ _ _ _
  rw [eval₂_eq'];simp only [eval,E.value_store];rfl
abbrev c := IsScalarTower.toAlgHom ℂ R (P R r)
theorem base (p : R) (x : Pt R) : eval E f (c p) (E.store x) = x p := by
  rw [agrees];exact eval₂_C _ _ _
theorem input (i : Fin r) (x : Pt R) : eval E f (X i) (E.store x) = f (E.store x) i := by
  rw [agrees];exact eval₂_X _ _ _
theorem scalar (b : ℂ) (x : Pt R) : eval E f (algebraMap ℂ (P R r) b) (E.store x) = b := by
  rw [IsScalarTower.algebraMap_apply ℂ R (P R r)]
  exact (base E f _ _).trans (x.commutes _)

variable (U : Set (Pt R)) (hf : ∀ x∈U,∀ i,ContDiffAt ℝ 2 (fun z => f z i) (E.store x))
def reading : Hartshorne.Reads ℂ (P R r) ((frame E).map '' U) (eval E f) where
  point _ h := atPoint E f h.choose
  agrees y h a := by
    exact (agrees E f a h.choose).symm.trans (congrArg (eval E f a) h.choose_spec.2)
  base := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ a
    exact (scalar E f a x).trans (scalar E f a y).symm
  smooth := by
    rintro _ ⟨x,hx,rfl⟩ a
    exact ⟨_,smooth E f a _ (hf x hx),Eventually.of_forall fun _ _ => rfl⟩
abbrev extend : Extension E U where
  L := P R r
  c := c
  value := eval E f
  reading := reading E f U hf
  above x _ a := base E f a x
end Variables

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Evaluating the coordinate differentials on analytic test germs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleGM AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleCompare
open AlgebraicBundleRelative AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase
open Weighted DeRham Filter Cycles.Chains
open scoped Topology AffineRings
variable {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    {E : Emb R} {U : Set (Pt R)} {J : Emb B} {V : Set (Pt B)}

open SharpLN.LN
namespace Flow
variable {l r n : ℕ} (a : Fin l → R) (o : Space l) (W : Space l → Fin r → ℂ)

def y (x : Pt R) : Space l := fun i => x (a i) - o i
def q (E : Emb R) (z : E.Ambient) : Space l := fun i => E.value (a i) z - o i
theorem spot (x : Pt R) : q a o E (E.store x) = y a o x :=
  funext fun _ => congrArg (·-_) (E.value_store _ _)
theorem smooth : ContDiff ℝ 2 (q a o E) :=
  contDiff_pi.mpr fun _ => (E.polynomial _).smooth.sub contDiff_const
def Hol (U : Set (Pt R)) := ∀x∈U,∀j,AnalyticAt ℂ (fun t => W t j) (y a o x)
variable {a o W} (h : Hol a o W U)
abbrev extension (E : Emb R) : Extension E U :=
  Variables.extend E (W ∘ q a o E) U (fun x hx j => by
    have hb := h x hx j
    rw [← spot (E := E)] at hb
    exact (hb.restrictScalars (𝕜 := ℝ)).contDiffAt.comp _ (smooth a o).contDiffAt)
abbrev symbol (j : Fin r) : (extension h E).L := MvPolynomial.X j
theorem weight (x : Pt R) (j) : (extension h E).eval x (symbol h j) = W (y a o x) j := by
  change Variables.eval _ _ _ _ = _
  rw [Variables.input,comp_apply,spot]
variable (z : Extension.test (E := E) (U := U) n)
abbrev T := (extension h E).take z
abbrev point := z.mem.choose
theorem atPoint : E.store (point z) = z.map z.point := z.mem.choose_spec.2
theorem mem : point z ∈ U := z.mem.choose_spec.1
def route (a : Fin l → R) (o : Space l) := q a o E ∘ z.map
theorem origin : route z a o z.point = y a o (point z) := by
  unfold route;rw [comp_apply,← atPoint,spot]
theorem diff : DifferentiableAt ℝ (route z a o) z.point :=
  ((smooth a o).differentiable (by simp) _).comp _ (z.smooth.differentiableAt (by simp))
theorem at' (b : (extension h E).L) : (T h z).point b = (extension h E).eval (point z) b :=
  ((extension h E).reading.point_apply z _ b).trans (congrArg _ (atPoint z).symm)
theorem loc (b : R) : (T h z).point (Variables.c b) = point z b := by
  rw [at'];exact (extension h E).above _ (mem z) _
theorem coordinate (i j) :
    (T h z).tangent (Variables.c (a i)) j = fderiv ℝ (route z a o) z.point (Cycles.frame n j) i := by
  let g := (extension h E).value (Variables.c (a i)) ∘ z.map
  have e : (fun x => route z a o x i) =ᶠ[𝓝 z.point] (fun x => g x-o i) := by
    filter_upwards [z.enters] with x hx
    obtain ⟨s,hs,he⟩ := hx
    change E.store s = z.map x at he
    change q a o E (z.map x) i = (extension h E).value _ (z.map x)-o i
    rw [← he,spot,(extension h E).above _ hs];rfl
  change fderiv ℝ g z.point _ = _
  rw [← fderiv_sub_const (o i),← e.fderiv_eq,fderiv_apply (diff z)];rfl
theorem expansion (v : Space l) (d : Space l →L[ℂ] ℂ) :
    d v = ∑ i,v i * d (Pi.single i 1) := by
  have eq := congrArg d ((Pi.basisFun ℂ (Fin l)).sum_repr v)
  simpa only [Pi.basisFun_repr,Pi.basisFun_apply,map_sum,map_smul,smul_eq_mul] using eq.symm
theorem derivative (i j) :
    (T h z).tangent (symbol h i) j =
      ∑ d,(T h z).tangent (Variables.c (a d)) j * Horizontal.direction d (fun t => W t i) (y a o (point z)) := by
  let g := (extension h E).value (symbol h i) ∘ z.map
  have e : g =ᶠ[𝓝 z.point] (fun t => W t i) ∘ route z a o := by
    filter_upwards [z.enters] with x hx
    obtain ⟨s,_,he⟩ := hx
    change E.store s = z.map x at he
    change (extension h E).value _ (z.map x) = W (q a o E (z.map x)) i
    rw [← he,spot];exact weight h s i
  change fderiv ℝ g z.point _ = _
  have hb := (h _ (mem z) i).differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [← origin z] at hb
  rw [e.fderiv_eq,(hb.comp _ (diff z).hasFDerivAt).fderiv,origin z]
  simp only [coordinate]
  exact expansion (fderiv ℝ (route z a o) z.point (Cycles.frame n j)) (fderiv ℂ (fun t => W t i) (y a o (point z)))
end Flow

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## One varying coordinate suffices for Stokes descent -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleGM AlgebraicBundleStokes AlgebraicBundleSheet AlgebraicBundleCompare
open AlgebraicBundleRelative AlgebraicBundleLine AlgebraicBundleDiagram AlgebraicBundleBase
open Weighted DeRham Filter Cycles.Chains
open scoped Topology AffineRings
variable {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
    {E : Emb R} {U : Set (Pt R)} {J : Emb B} {V : Set (Pt B)}

open SharpLN.LN
namespace Flow
variable {l r n : ℕ} (a : Fin l → R) (o : Space l) (W : Space l → Fin r → ℂ)

variable {a o W} (h : Hol a o W U) (z : Extension.test (E := E) (U := U) n)
    (d : Fin l) (he : ∀ i,i≠d → ∀ x∈U,∀ t∈U,x (a i)=t (a i))
    (b : Fin l → Fin r → Fin r → R)
    (hb : ∀ x∈U,∀ j,Horizontal.direction d (fun t => W t j) (y a o x) = -(∑ i,W (y a o x) i * x (b d i j)))

include he in
theorem zero (i) (hi : i≠d) : (T h z).tangent (Variables.c (a i)) = 0 := by
  let g := (extension h E).value (Variables.c (a i)) ∘ z.map
  have e : g =ᶠ[𝓝 z.point] fun _ => point z (a i) := by
    filter_upwards [z.enters] with t ht
    obtain ⟨s,hs,hx⟩ := ht
    change E.store s = z.map t at hx
    change (extension h E).value _ (z.map t) = _
    rw [← hx,(extension h E).above _ hs]
    exact he i hi s hs _ (mem z)
  funext j
  change fderiv ℝ g z.point _ = 0
  rw [e.fderiv_eq];simp
include he in
theorem aligns (i) :
    (T h z).tangent (Variables.c (a i)) = (if i=d then 1 else 0:ℂ) • (T h z).tangent (Variables.c (a d)) := by
  by_cases e : i=d
  · simp [e]
  rw [ite_eq_right e,zero_smul,zero h z d he i e]

theorem speed (j) :
    Weighted.rate Variables.c (T h z) (symbol (E := E) h) (fun i => if i=d then 1 else 0) b j =
      -(∑ i,W (y a o (point z)) i * point z (b d i j)) := by
  unfold Weighted.rate
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single d]
  · simp only [↓reduceIte,mul_one]
    rw [loc,at',weight]
  · intro k _ hk;simp only [hk,↓reduceIte,mul_zero,zero_mul]
  · simp

include he hb in
theorem solves (j) :
    (T h z).tangent (symbol h j) =
      Weighted.rate Variables.c (T h z) (symbol (E := E) h) (fun i => if i=d then 1 else 0) b j •
        (T h z).tangent (Variables.c (a d)) := by
  funext k
  rw [derivative,Finset.sum_eq_single d,hb _ (mem z),speed,Pi.smul_apply,smul_eq_mul,mul_comm]
  · intro i _ hi;rw [zero h z d he i hi,Pi.zero_apply,zero_mul]
  · simp
end Flow

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Horizontal evaluation along an arbitrary transported pair on a coordinate line -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

open SharpLN.LN
namespace Column
variable (o : Space A.n) (U : Space A.n → Fin A.r → ℂ)
abbrev y := Flow.y A.D.x o
abbrev coeff := U ∘ y A o
variable (E O) (d : Fin A.n)
def Axis := ∀ i,i≠d → ∀ x∈O,∀ t∈O,x (A.D.x i) = t (A.D.x i)
def Dual := ∀ x∈O,∀ j,Horizontal.direction d (fun t => U t j) (y A o x) =
  -(∑i,U (y A o x) i * x (matrix A d i j))
variable {E O} (h : Flow.Hol A.D.x o U O)
omit [∀i,Algebra.Smooth K (S.R i)] in
include h in
theorem hol (i) : Flow.Hol (t (S.R i) A.D) o U (Inside.locus S O i) :=
  fun x hx j => h (S.projection i x) hx j
def carrier : Carrier S E O (coeff A o U) where
  M i := Flow.extension (hol A o U h i) (E i)
  a i := Flow.symbol (E := E i) (hol A o U h i)
  same i x _ j := Flow.weight (hol A o U h i) x j
theorem along (a : Axis A O d) (b : Dual A O o U d) :
    (carrier (E := E) A o U h).Along A := by
  intro i n z
  let g := hol A o U h i
  have ha : ∀l,l≠d → ∀ x∈Inside.locus S O i,∀ z∈Inside.locus S O i,
      x (t (S.R i) A.D l)=z (t (S.R i) A.D l) :=
    fun l hl x hx z hz => a l hl (S.projection i x) hx (S.projection i z) hz
  refine ⟨Variables.c (t (S.R i) A.D d),fun i => if i=d then 1 else 0,Flow.aligns g z d ha,?_⟩
  exact Flow.solves g z d ha (Forms.entry (A := A) i) (fun x hx j => b (S.projection i x) hx j)

include h in
theorem step [Algebra.Smooth ℂ K] (a : Axis A O d) (b : Dual A O o U d) (c : Inside.Captures S E O)
    {x y' : Pt K} (γ : Path x y') (e : ∀i,γ i ∈ O)
    (v : Cycle S k x) (v' : Cycle S k y') (t : Related S γ k v v') :
    (∑ j,U (y A o x) j * A.row x v j) = ∑ j,U (y A o y') j * A.row y' v' j :=
  (carrier A o U h).travels A (along A o U d h a b) c γ e v v' t
end Column

end SharpPeriods.AlgebraicBundleTransport
