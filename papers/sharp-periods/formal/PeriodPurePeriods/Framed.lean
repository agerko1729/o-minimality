module

public import PeriodPurePeriods.Local
public import PeriodAlgebraicBundleCompare.Affine
public import PeriodSpecializationAffine.Glue
public import PeriodRationalSections.Horizontal

@[expose] public section

/-! # Recovering an algebraic one-form from its imaginary periods. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePeriods
open AlgebraicBundleSheet
open AlgebraicBundleLine Cycles.Chains
open scoped AffineRings
open AlgebraicBundleForms AlgebraicBundleStokes
variable {R J : Type} [CommRing R] [Algebra ℂ R] [Fintype J]
    {E : Emb R} {X : Sheet ℂ R J} {U : Set (Pt R)}

open DeRham (Omega)
variable (E) (η : Omega ℂ R 1) (u : Pt R → ℝ)

def Potential := ∀σ : (kind E univ).pick 1,
  (AlgebraicBundleCompare.read E univ 1 η σ).im = u (σ.val (.single 1))-u (σ.val (.single 0))

theorem Potential.pull {S : Type} [CommRing S] [Algebra ℂ S] (F : Emb S) (f : R →ₐ[ℂ] S)
    (h : Potential E η u) : Potential F (DeRham.pull f 1 η) (u ∘ SmoothDescent.pre f) := by
  intro σ
  let τ : (kind E univ).pick 1 := ⟨(SmoothDescent.pre f).comp σ.val,
    fun _ => mem_univ _,SmoothDescent.tame_forward E F f σ.prop.2⟩
  rw [AlgebraicBundleCompare.natural E univ F univ f η τ σ (fun _ => rfl)]
  exact h τ

theorem framed [Algebra.Smooth ℂ R] (X : Sheet ℂ R J) (hd : DeRham.d ℂ R 1 η=0)
    (hu : Potential E η u) : (∀x,PurePotential.Regular u x) ∧ (IsLocallyConstant u → η=0) := by
  let v : Coframe.Series ℂ R := Pi.single 1 η
  have one : v 1 = η := Pi.single_eq_same _ _
  have z (n : ℕ) (h : n≠1) : v n = 0 := Pi.single_eq_of_ne h _
  have dv : (SmoothDescent.total ℂ R).d v = 0 := by
    funext n
    cases n with
    | zero => rfl
    | succ n =>
      change DeRham.d ℂ R n (v n) = 0
      by_cases h : n=1
      · subst n; rwa [one]
      · rw [z n h,map_zero]
  let w := X.frame.mixed v
  have dw : Alt.delta X.frame.frame w=0 := by
    have h := (SmoothDescent.encode X.frame).chain v
    rwa [dv,map_zero] at h
  have hw : w.val∈Cartan.homogeneous J R 1 := by
    intro t ht
    change X.frame.encode t.length (v t.length) t = 0
    rw [z _ ht,map_zero]; rfl
  have p (σ : (kind E univ).pick 1) :
      ((ordinary E X univ).send w 1 σ).im = u (σ.val (.single 1))-u (σ.val (.single 0)) := by
    have h := congrArg (fun k : (kind E univ).Cochain => k 1 σ) (AlgebraicBundleCompare.framed E X v)
    change (ordinary E X univ).send w 1 σ = AlgebraicBundleCompare.read E univ 1 (v 1) σ at h
    rw [h,one]
    exact hu σ
  have a := model w hw dw u p
  refine ⟨fun x => (a x).1,fun h => ?_⟩
  have : IsReduced R := SpecializationAffine.reduced
  have b : w=0 := by
    apply Subtype.ext
    funext t
    by_cases ht : t.length=1
    · obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp ht
      apply RationalSections.ext
      intro x
      exact ((a x).2 ((h.eventually_eq x).mono fun _ h => h.le) i).trans (map_zero x).symm
    · exact hw t ht
  have e : v=0 := ((X.frame.mixed).map_eq_zero_iff).mp b
  exact one.symm.trans (congrFun e 1)

end SharpPeriods.PurePeriods
