module

public import PeriodAffineArithmetic.Coframe

public import PeriodAlgebraicBundleApproach.Segments

@[expose] public section

/-! # Continuation of solutions of nonsingular finite linear systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleApproach

open Filter
open scoped Topology
namespace Solve
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : X → Matrix (Fin n) (Fin n) ℂ} {z : X}
    (hM : ∀i j,ContinuousAt (fun x => M x i j) z)
include hM
theorem det : ContinuousAt (fun x => (M x).det) z := by
  have h : ContinuousAt M z := continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (hM i))
  exact continuous_id.matrix_det.continuousAt.comp h

theorem solve (h : (M z).det ≠ 0) {f u : X → Fin n → ℂ}
    (hf : ∀i,ContinuousAt (fun y => f y i) z) (hu : ∀ y,(M y).mulVec (u y) = f y) (i : Fin n) :
    ContinuousAt (fun y => u y i) z := by
  have hd := det hM
  have hc : ContinuousAt (fun y => ((M y).updateCol i (f y)).det) z := by
    apply det
    intro a b
    simp only [Matrix.updateCol_apply]
    split
    · exact hf a
    exact hM a b
  apply (hc.div hd h).congr
  filter_upwards [hd.eventually_ne h] with y hn
  have eq : (M y).cramer (f y) = (M y).det • u y :=
    Matrix.mulVec_injective_of_det_ne_zero hn (by rw [Matrix.mulVec_cramer,Matrix.mulVec_smul,hu])
  change ((M y).updateCol i (f y)).det / (M y).det = u y i
  rw [← Matrix.cramer_apply,eq,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hn]
end Solve

end SharpPeriods.AlgebraicBundleApproach


end

/-! ## Transporting a local basis to read a period in a fixed frame -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleApproach

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
open AlgebraicBundlePeriod
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D)
variable [Algebra.Smooth ℂ K] {k r : ℕ}
abbrev Rows (S : Rings K G) (k r : ℕ) := ∀ x, Cycle S k x ≃ₗ[ℂ] (Fin r → ℂ)
def Behaves (u : Rows S k r) :=
  ∀ (x : Pt K) (a : Cycle S k x),∃ O∈𝓝 x,∃ b : Section S k,
    b x = a ∧ Parallel S O k b ∧ ContinuousAt (fun y => u y (b y)) x
variable (u : Rows S k r) (v : S.H k)

def coefficients (x : Pt K) (i : Fin r) := period S E x k v ((u x).symm (Pi.single i 1))
theorem pairing (x) (b : Cycle S k x) :
    ∑i,u x b i * coefficients S E u v x i = period S E x k v b := by
  let f := (period S E x k v).comp (u x).symm.toLinearMap
  have h := congrArg f ((Pi.basisFun ℂ (Fin r)).sum_repr (u x b))
  simp only [Pi.basisFun_repr,Pi.basisFun_apply,map_sum,map_smul,smul_eq_mul] at h
  exact h.trans (congrArg (period S E x k v) ((u x).symm_apply_apply b))
def Surjects (S : Rings K G) :=
  ∀ p : C(Time,Pt K), AlgebraicBundleLimits.Segment.Surjects S p 0

theorem approached (hb : Behaves S u) (hs : Surjects S) (i : Fin r) :
    AlgebraicBundleExtension.Approach D.x (fun x => coefficients S E u v x i) := by
  apply approach S E
  intro x
  choose O hO b bx bp bc using fun j : Fin r => hb x ((u x).symm (Pi.single j 1))
  refine ⟨⋂j,O j,iInter_mem.mpr hO,fun P hz hp hc => ?_⟩
  let A : Pt K → Matrix (Fin r) (Fin r) ℂ := fun y j => u y (b j y)
  have e : A x=1 := by
    ext j l
    change u x (b j x) l = _
    rw [bx,LinearEquiv.apply_symm_apply,Pi.single_apply,Matrix.one_apply]
    simp only [eq_comm (a := l)]
  let f : Time → Fin r → ℂ := fun y j => period S E (P.p y) k v (b j (P.p y))
  have hf (j) : ContinuousAt (fun y => f y j) 0 :=
    AlgebraicBundlePeriod.continuity S E P hc (hs _) (b j)
      (fun _ _ γ hγ => bp j _ _ γ (fun t => mem_iInter.mp (hp (hγ t)) j)) v
  have he (y : Time) : (A (P.p y)).mulVec (coefficients S E u v (P.p y)) = f y :=
    funext fun j => pairing S E u v _ _
  have ha (j l) : ContinuousAt (fun t => A (P.p t) j l) 0 :=
    (continuousAt_pi.mp (bc j) l).comp_of_eq P.p.continuous.continuousAt hz
  exact Solve.solve (M := fun y => A (P.p y)) ha (by rw [hz,e,Matrix.det_one];exact one_ne_zero)
    (u := fun y => coefficients S E u v (P.p y)) hf he i

end SharpPeriods.AlgebraicBundleApproach


end

/-! ## From generic algebraicity of a Betti functional to regularity at every point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleApproach

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open AlgebraicBundleTransport Cycles.Chains Filter
open scoped Topology AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {O W : Set (Pt K)} {x y : Pt K}
open AlgebraicBundleRelative AlgebraicBundleLimits AlgebraicBundleBase Weighted
open AlgebraicBundleTruncation (Clock Time)
open AlgebraicBundleTruncation.Diagram (send reduction)
open AlgebraicBundlePeriod
variable {m : ℕ} {D : Coframe.Coordinates ℂ K (Fin m)} (P : Clock D)
variable [Algebra.Smooth ℂ K] {k r : ℕ}
open AlgebraicBundleExtension
variable (u : Rows S k r) (v : S.H k)

def Represents (a : Fin r → K) := ∀ x b, ∑i,x (a i) * u x b i = period S E x k v b
theorem criterion (a) : Represents S E u v a ↔ ∀x i, coefficients S E u v x i = x (a i) := by
  constructor
  · intro h x i
    have t := h x ((u x).symm (Pi.single i 1))
    rw [LinearEquiv.apply_symm_apply,Finset.sum_eq_single i] at t
    · rwa [Pi.single_eq_same,mul_one,eq_comm] at t
    · intro j _ hj;rw [Pi.single_eq_of_ne hj,mul_zero]
    · simp
  intro h x b;rw [← pairing S E u v x b]
  exact Finset.sum_congr rfl fun i _ => by rw [h,mul_comm]

theorem extend (D : Coframe.Coordinates ℂ K (Fin m)) (hb : Behaves S u) (hs : Surjects S)
    (hg : ∀ i,DenseRegular (fun x => coefficients S E u v x i)) : ∃!a,Represents S E u v a := by
  choose a ha hu using fun i =>
    AlgebraicBundleExtension.extend (AffineArithmetic.coordinates D) (hg i) (approached S E u v hb hs i)
  exact ⟨a,(criterion S E u v a).mpr (fun x i => ha i x),
    fun b he => funext fun i => hu i _ (fun x => (criterion S E u v b).mp he x i)⟩

structure Claims : Prop where
  regular : ∀ {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] {G : Diagram.Shape}
    (S : Rings K G) (E : S.Presentation) {k r n : ℕ} (u : Rows S k r) (v : S.H k)
    (_ : Coframe.Coordinates ℂ K (Fin n)),Behaves S u → Surjects S →
    (∀ i,DenseRegular (fun x => coefficients S E u v x i)) → ∃!a,Represents S E u v a
theorem verified : Claims := ⟨fun S E _ _ _ u v D hb hs hg => extend S E u v D hb hs hg⟩

end SharpPeriods.AlgebraicBundleApproach
