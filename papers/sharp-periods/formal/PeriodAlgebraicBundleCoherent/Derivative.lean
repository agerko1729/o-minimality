module

public import PeriodAlgebraicBundleCoherent.Free

@[expose] public section

/-! # Coordinate derivatives of arbitrary relative cohomology classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open AlgebraicBundleCut AlgebraicBundleRealization.Transfer
open AlgebraicBundleRealization.Coordinates (old)
variable [∀i,Algebra.Smooth K (S.R i)] {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
abbrev rate (k : ℕ) (i : Fin n) := ((S.respects D (S.smooth D)).operators k).d i
variable {S} {L : Type} [CommRing L] [Algebra ℂ L] {T : Rings L G}
  [∀i,Algebra.Smooth L (T.R i)] {m : ℕ} (B : Coframe.Coordinates ℂ L (Fin m))
  {u : K →ₐ[ℂ] L} (v : AlgebraicBundleBase.Morphism u S T)
theorem compatible : AlgebraicBundleRealization.Transfer.Compatible (S.family D (S.smooth D)) (T.family B (T.smooth B)) u v.abs.total v.rel where
  projection x := funext fun i => funext fun n => v.project i n (x i n)
  scale b x := funext fun i => funext fun n => by
    change algebraMap L (T.R i) (u b) • DeRham.pull (v.map i) n (x i n) =
      DeRham.pull (v.map i) n (algebraMap K (S.R i) b • x i n)
    rw [DeRham.pull_smul,v.base]
theorem chain (i : Fin m) (w : S.H k) :
    rate T B k i (v.coho k w) = ∑ j,restricted T k (jac u D B i j) (v.coho k (rate S D k j w)) := by
  apply Subtype.ext;rw [Submodule.coe_sum]
  exact (compatible D B v).derivative i w.val
theorem moves (i : Fin n) (j : Fin m) (h : FormalConnection.Related u (D.component i) (B.component j))
    (w : S.H k) : rate T B k j (v.coho k w) = v.coho k (rate S D k i w) := by
  have eq (l : Fin n) : jac u D B j l = if i=l then 1 else 0 := by
    change B.component j (u (D.x l))=_
    rw [h]
    change u ((D.frame i).op (D.x l))=_
    rw [D.dual]
    by_cases e : i=l <;> simp [e]
  rw [chain D B v]
  rw [Finset.sum_eq_single i]
  · simp [eq]
  · intro b _ hb; simp [eq,Ne.symm hb]
  · simp
theorem related (a : K) (i : Fin n) :
    FormalConnection.Related (Schemes.localize a) (D.component i) ((old D a).component i) :=
  AlgebraicBundleResidue.Coordinates.extension D _ (AlgebraicBundleResidue.Coordinates.away K (Schemes.Away a) a) i
end SharpPeriods.AlgebraicBundleCoherent


end

/-! ## Covariance on principal restrictions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCoherent
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle
variable [Algebra.Smooth ℂ K]
namespace Model
variable {S} (V : Model S k) {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open AlgebraicBundleCut
open AlgebraicBundleRealization.Coordinates (old)
open Schemes (Away localize)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
variable [∀i,Algebra.Smooth K (S.R i)]
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem scale_apply (a : K) (w : S.H k) : V.map D (restricted S k a w) = a • V.map D w :=
  V.scale D a w
def error (i : Fin n) (w : S.H k) :=
  V.flat.apply (D.component i) (V.map D w) - V.map D (rate S D k i w)
theorem move_error (a : K) (i : Fin n) (w : S.H k) :
    (V.tensor (Away a)).error (old D a) i ((incl (Away a) S).coho k w) = localize a ∘ V.error D i w := by
  open FreeConnection in
  let f := localize a
  let e := standard (Away a) V.size
  let q := copy f e
  have hc (v) : q v = f ∘ v := funext (ArithmeticPullback.copy f v)
  have h (v) : q (V.flat.apply (D.component i) v) =
      (V.tensor (Away a)).flat.apply ((old D a).component i) (q v) :=
    FreeConnection.natural _ _ V.q _ _ f e q (copy_smul f e) (copy_standard f e) _ (related D a i) v
  have m (u) : (V.tensor (Away a)).map (old D a) ((incl (Away a) S).coho k u) = q (V.map D u) :=
    (V.change D _ _ u).trans (hc _).symm
  rw [← hc,error,error,moves D (old D a) (incl (Away a) S) i i (related D a i) w,m,m,map_sub,h]

theorem generic [IsDomain K] :
    ∃ a : K, a ≠ 0 ∧ Bijective ((V.tensor (Away a)).map (old D a)) ∧
      ∀ i w, (V.tensor (Away a)).error (old D a) i w = 0 := by
  obtain ⟨a,r,v,ha,h⟩ := AlgebraicBundleCut.generic S D k
  have := IsLocalization.Away.isDomain (Away a) ha
  let B : Ready (AlgebraicBundleBase.tensor (Away a) S) k :=
    ⟨n,old D a,(h a dvd_rfl).1,r,_,(h a dvd_rfl).2⟩
  refine ⟨a,ha,(V.tensor (Away a)).onto_basis B,fun i w => ?_⟩
  exact sub_eq_zero.mpr ((V.tensor (Away a)).derivative_basis B i w)

omit [Algebra.Smooth ℂ K] in
theorem embeds [IsDomain K] {a : K} (ha : a ≠ 0) : Injective (localize a) :=
  IsLocalization.injective (Away a) (powers_le_nonZeroDivisors_of_noZeroDivisors ha)

theorem domain [IsDomain K] (i : Fin n) (w : S.H k) : V.error D i w=0 := by
  obtain ⟨a,ha,_,h⟩ := V.generic D
  funext j
  apply embeds ha
  exact (congrFun ((V.move_error D a i w).symm.trans (h i _)) j).trans (map_zero _).symm

theorem derivative (i : Fin n) (w : S.H k) :
    V.flat.apply (D.component i) (V.map D w) = V.map D (rate S D k i w) := by
  apply sub_eq_zero.mp
  change V.error D i w = 0
  funext j
  by_contra h
  obtain ⟨a,ha,hu⟩ := principal_domain D h
  have := ha
  exact hu (congrFun ((V.move_error D a i w).symm.trans ((V.tensor (Away a)).domain _ _ _)) j)
end Model
end SharpPeriods.AlgebraicBundleCoherent
