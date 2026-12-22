module

public import Speissegger.Recovery.SphereRelabel
public import Hilbert16.Compactify

@[expose] public section

/-!
# Families homogeneous in unbounded parameters

A compact set containing the normalized parameters is obtained
by keeping the scalar s=1/(1+q(a)) and the vector s·a, where q
is a positive definite quadratic form. The first coordinate
allows exact recovery of a by division.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Space → Space} {L : Set Atom}

def coeffDomain (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] :
    Set (ℝ × A) := Icc 0 1 ×ˢ ((Domain.coords A) ⁻¹' Metric.closedBall 0 1)

def normalize (m : A) := (Compactify.scale m,Compactify.scale m • m)
def normalized (V : A × Space → Space) (w : (ℝ × A) × Space) := V (w.1.2,w.2)

theorem normalize_injective : Function.Injective (normalize (A := A)) := by
  have h (m : A) : (normalize m).1⁻¹ • (normalize m).2 = m :=
    inv_smul_smul₀ (Compactify.scale_pos m).ne' m
  exact (show Function.LeftInverse (fun w : ℝ × A => w.1⁻¹ • w.2) normalize from h).injective

theorem normalize_mem (m : A) : normalize m ∈ coeffDomain A :=
  (Compactify.lift_mem (π := (0 : A →L[ℝ] ℝ)) (z := m) (mem_univ _)).2

theorem coeffDomain_compact : IsCompact (coeffDomain A) :=
  isCompact_Icc.prod ((Domain.coords A).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _))

theorem coeffDomain_definable : Definable L (coeffDomain A) := by
  let p := DefMap.var (T := L) (X := ℝ × A)
  let m := DefMap.const (T := L) (X := ℝ × A) (1:ℝ)
  have he : coeffDomain A = {w | ¬ w.1 < 0} ∩ {w | ¬ 1 < w.1} ∩ {w | ¬ 1 < Domain.quad w.2} := by
    ext ⟨s,b⟩
    have h : ‖Domain.coords A b‖^2 ≤ 1 ↔ ‖Domain.coords A b‖ ≤ 1 := by
      have hn := norm_nonneg (Domain.coords A b)
      constructor <;> intro h <;> nlinarith
    simp only [coeffDomain,mem_prod,mem_Icc,mem_preimage,mem_closedBall_zero_iff,
      mem_inter_iff,mem_ofPred_eq,not_lt,Domain.quad,h]
  rw [he]
  exact ((p.fst.less (DefMap.const (0:ℝ))).compl.inter (m.less p.fst).compl).inter (m.less p.snd.quad).compl

theorem normalize_definable : DefMap L univ (normalize (A := A)) := by
  let p := DefMap.var (T := L) (X := A)
  let c := DefMap.const (T := L) (X := A) (1:ℝ)
  have h : DefMap L univ (Compactify.scale (A := A)) :=
    (Recovery.totalQuotient_definable c (c.add p.quad)).congr (fun _ _ => by simp [Compactify.scale])
  exact h.pair (h.smul p)

theorem homogeneous_embeds (ha : AnalyticOnNhd ℝ V (univ ×ˢ globe))
    (ht : ∀ m, Tangent (fun z => V (m,z)))
    (he : ∀ (m : A) (r : ℝ), 0 < r → ∀ z ∈ globe, V (r • m,z) = r • V (m,z)) :
    Embeds V normalize (coeffDomain A) (normalized V) := by
  have hu : AnalyticOnNhd ℝ (normalized V) (coeffDomain A ×ˢ globe) := by
    intro w hw
    let f := fun p : (ℝ × A) × Space => (p.1.2,p.2)
    have hf : AnalyticAt ℝ f w := (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    exact (ha (f w) ⟨mem_univ _,hw.2⟩).comp hf
  exact ⟨coeffDomain_compact,coeffDomain_definable,intrinsic_of_ambient hu,fun q _ => ht q.2,
    normalize_definable,normalize_injective,normalize_mem,fun m =>
      ⟨Compactify.scale m,Compactify.scale_pos m,he m _ (Compactify.scale_pos m)⟩⟩

end Speissegger.Sphere
