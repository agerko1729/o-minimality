module

public import PeriodRelativeBettiDisc.Motion
public import PeriodRelativeBettiDisc.Truncate
public import PeriodRelativeBettiDisc.Germs
public import PeriodRelativeBettiDisc.Finite

@[expose] public section

/-!
# A deformation through complex points to an algebraic curve germ
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Set Filter Function Variation.SmoothBase CurveTest.DiscGerm
open scoped Classical Topology CurveTest.DiscGerm AffineRings

variable {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (Q : Equations B n)
  {t : Fin n → B} {d : Fin n → Derivation ℂ B B} (hc : Variation.Coordinates t d)
  (A : Germ B)

def coords (z : ℂ) (i : Fin (n+Q.a)) := A.point z (Q.morphism (MvPolynomial.X i))

theorem coords_value (z : ℂ) (p : Poly (n+Q.a)) : val p (coords Q A z) = A.point z (Q.morphism p) := by
  have he : MvPolynomial.aeval (coords Q A z) = (A.point z).comp Q.morphism := by ext i; simp [coords]
  exact DFunLike.congr_fun he p

def Locus (y : Vec (n+Q.a)) := ∀ j, val (Q.equation j) y = 0

theorem coords_locus (z : ℂ) : Locus Q (coords Q A z) := by
  intro i
  rw [coords_value,Q.rel,map_zero]

def model (y : Vec (n+Q.a)) (h : Locus Q y) : B →ₐ[ℂ] ℂ :=
  Q.morphism.liftOfSurjective Q.onto (MvPolynomial.aeval y) (by
    rw [← Q.spans,Ideal.span_le]
    rintro _ ⟨j,rfl⟩
    exact h j)

theorem reading (y : Vec (n+Q.a)) (h : Locus Q y) (a : B) : model Q y h a = val (Q.repr a) y := by
  have e : Q.morphism (Q.repr a) = a := Q.affine.lift_eq _
  exact (congrArg (model Q y h) e.symm).trans (AlgHom.liftOfSurjective_apply _ _ _ _ _)

include hc in
theorem vary : ∃ x : ℂ × ℂ → Vec (n+Q.a), MerVec (fun z => x (z,1)) ∧
    (∀ i, ∃ r ∈ ground, Rep r (fun z => val (Q.repr (t i)) (x (z,1)))) ∧
    ∀ᶠ z in 𝓝[≠] (0:ℂ), x (z,0) = coords Q A z ∧
      ∀ v : ℂ, ‖v‖ ≤ 1 → AnalyticAt ℂ x (z,v) ∧ Locus Q (x (z,v)) := by
  let p := Q.system t
  let a := coords Q A
  have hm : MerVec a := fun _ => A.meromorphic _
  have hu (z : ℂ) : IsUnit (AlgebraicChart.matrix p (a z)) :=
    ((AlgebraicBundle.all_points Q t hc _).mpr (coords_locus Q A z)).1
  obtain ⟨k,hk⟩ := motion p a hm (.of_forall hu)
  choose r hr b hb h₀ he using fun i => approximate (A.meromorphic (t i)) k
  let c (z : ℂ) : Vec (n+Q.a) := Fin.append (fun i => b i z) 0
  have hA : AnalyticAt ℂ c 0 := by
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [c,Fin.append_left] using hb i
    | right i => simp only [Fin.append_right]; exact analyticAt_const
  have hB : c 0 = 0 := by
    funext i
    induction i using Fin.addCases <;> simp [c,h₀]
  obtain ⟨x,hx,hw⟩ := hk c hA hB
  have ht (w : Vec (n+Q.a)) (i : Fin n) :
      AlgebraicChart.evaluate p w (i.castAdd Q.a) = val (Q.repr (t i)) w := by
    change val (Q.system t _) w = _
    simp only [Equations.system,Fin.append_left]
  have hs (w : Vec (n+Q.a)) (j : Fin Q.a) :
      AlgebraicChart.evaluate p w (Fin.natAdd n j) = val (Q.equation j) w := by
    change val (Q.system t _) w = _
    simp only [Equations.system,Fin.append_right]
  refine ⟨x,hx 1,fun i => ⟨r i,hr i,(he i).congr ?_⟩,?_⟩
  · filter_upwards [hw] with z hz
    have e := congrFun (hz.2 1 (by simp)).2 (i.castAdd Q.a)
    have hi : Q.morphism (Q.repr (t i)) = t i := Q.affine.lift_eq _
    simpa only [ht,Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,coords_value,hi,c,Fin.append_left,one_mul] using e.symm
  filter_upwards [hw] with z hz
  refine ⟨hz.1,fun v hv => ⟨(hz.2 v hv).1,fun j => ?_⟩⟩
  have e := congrFun (hz.2 v hv).2 (Fin.natAdd n j)
  simpa only [hs,Pi.add_apply,Pi.smul_apply,c,Fin.append_right,Pi.zero_apply,smul_zero,add_zero,a,
    coords_locus Q A z j] using e

end SharpPeriods.RelativeBetti.DiscMonodromy
