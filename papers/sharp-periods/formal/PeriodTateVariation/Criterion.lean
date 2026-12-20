module

public import PeriodTateVariation.Polarization
public import PeriodFiniteHodge.Bounds
public import PeriodAdmissibleTate

@[expose] public section

/-!
# An exact finite-monodromy criterion for integral Tate polarizations
-/

noncomputable section

namespace SharpPeriods.TateVariation

open Set Function Filter AlgebraicGeometry GeometricPeriods
open scoped Classical ComplexOrder Schemes Topology
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ}


open AdmissibleBetti (Filtration Weights)
open HodgeWeights (Flag)
variable {W : Filtration P l} {c : Fin l → ℤ} (w : Weights W c) (h : Bounded w)
  (F : ℤ → Flag P) (a : ℕ → ℤ)
open FiniteHodge (Positive Bil)

structure Integral where
  B : ∀ i x,Bil (V W i x)
  positive : ∀ i x,Positive (full w i x) (B i x)
  invariant : ∀ i {x y : Schemes.Point S} (γ : Path x y) v u,
    B i y (act w i γ v) (act w i γ u)=B i x v u

theorem criterion : Nonempty (Integral w) ↔ Bounded w := by
  constructor
  · rintro ⟨t⟩ i s
    refine (FiniteHodge.group_finite (t.positive i s)).subset ?_
    rintro _ ⟨γ,rfl⟩
    exact ⟨fun v hv => (agrees w i γ v).mpr hv,t.invariant i γ⟩
  exact fun b => ⟨⟨fun i => form w i b,fun i => good w i b,fun i _ _ γ => bilinear w i γ b⟩⟩

theorem identity (k : ∀ (s : Schemes.Point S) (γ : Path s s),
    AdmissibleGraded.Trivial (AdmissibleBetti.TC P γ-1) (W s)) : Bounded w := by
  intro i s
  refine (finite_singleton (LinearEquiv.refl ℂ (V W i s))).subset ?_
  rintro _ ⟨γ,rfl⟩
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨u,rfl⟩ := (low W i s).mkQ_surjective v
  change (low W i s).mkQ (lift w i γ u)=(low W i s).mkQ u
  exact (Submodule.Quotient.eq _).mpr (k s γ i u.property)

variable (p : Cuts W F a)
abbrev centers (a : ℕ → ℤ) (i : Fin l) := weight a i.val

include h p in
theorem all {r : ℝ} (g : C(RelativeBetti.Monodromy.punctured r,Schemes.Point S))
    (hg : RelativeBetti.DiscMonodromy.Meromorphic g) :
    AdmissibleBetti.All g W (centers a) := by
  have v : RationalHodge.Weights (data w h F a p) :=
    ⟨fun x i => w.increases x (Fin.castSucc_le_succ i),w.parallel⟩
  have d : AdmissibleTate.Diagonal (data w h F a p) := by
    intro _ _ j t
    exact (t (Subsingleton.elim (α:=Fin 1) _ _)).elim
  exact AdmissibleTate.all v (rational w h F a p) d
    (fun _ _ e => mul_lt_mul_of_pos_left (p.increasing e) (by decide)) (by simp) g hg


end SharpPeriods.TateVariation
