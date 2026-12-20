module

public import PeriodRegularSections.Scalar
public import PeriodBoundaryTransport.Weights

@[expose] public section

/-!
# Analyticity of cohomology coordinates dual to a horizontal frame
-/

noncomputable section

namespace SharpPeriods.RegularSections

open Set Function Filter AlgebraicGeometry CategoryTheory GeometricPeriods AlgebraicBundle
open scoped Classical Schemes Topology AffineRings AlgebraicGeometry
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P) (C : Chart D.M)


abbrev Sect (P : Pair S) := ∀ x,MixedComparison.V P x
abbrev row (v : Sect P) (j : Fin C.r) (x : RationalEtale.Pt C.ring) :=
  BoundaryMixed.read D C x (v (Op.point C.U x)) j

variable (v : Sect P) {q : RationalEtale.Pt C.ring} (u : RationalSections.Local C.t q)
local notation "x₀" => Op.point C.U q
local notation "w₀" => RationalEtale.coords C.t q

theorem track : Tendsto (RationalMorphism.track C u) (𝓝 w₀) (𝓝 x₀) :=
  (Op.embedding C.U).continuous.continuousAt.tendsto.comp u.tendsto

theorem flat (hv : v∈P.germs x₀) (j : Fin C.r) :
    AnalyticAt ℂ (row D C v j ∘ u.g) w₀ := by
  obtain ⟨A,hx,_⟩ := solutions D.F x₀ univ_mem
  let L := C.linear x₀ (Op.mem C.U q)
  let f := fun i : Fin C.r => A.family ((A.basis x₀ hx).symm (L.symm (Pi.single i 1)))
  let M : RationalFunctions.V C.n → Matrix (Fin C.r) (Fin C.r) ℂ :=
    fun y i k => RationalMorphism.read C (f i) k (u.g y)
  have hm (i k) : AnalyticAt ℂ (fun y => M y i k) w₀ :=
    (RationalMorphism.equation C u (A.flat _) hx k).1
  have he : M w₀=1 := by
    ext i k
    rw [show M w₀ i k=RationalMorphism.read C (f i) k q by simp [M,u.center]]
    change L (f i x₀) k=_
    rw [show f i x₀=L.symm (Pi.single i 1) from (A.eqn _ hx _).symm.trans
      ((A.basis _ hx).apply_symm_apply _),L.apply_symm_apply]
    simp [Pi.single_apply,Matrix.one_apply,eq_comm]
  let e := fun i => D.identify.toDR x₀ (v x₀) (f i x₀)
  let b := fun y k => row D C v k (u.g y)
  have hg : ∀ᶠ y in 𝓝 w₀,(M y).mulVec (b y)=e := by
    have h := (D.identify.flat x₀ v).mp hv
    have k (i) : ∀ᶠ z in 𝓝 x₀,D.identify.toDR z (v z) (f i z)=e i :=
      h A.O (A.opened.mem_nhds hx) (f i) (A.flat _)
    filter_upwards [(track D C u).eventually (eventually_all.mpr k)] with y hy
    funext i
    exact (dotProduct_comm _ _).trans ((BoundaryTransport.pairing D C (Op.mem _ _) _ _).symm.trans (hy i))
  exact RationalSections.analytic_solve (f:=fun _ => e) (u:=b) hm (by rw [he,Matrix.det_one];exact one_ne_zero)
    (fun _ => analyticAt_const) hg j


end SharpPeriods.RegularSections
