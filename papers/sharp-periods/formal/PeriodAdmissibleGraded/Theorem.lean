module

public import PeriodAdmissibleGraded.Plane

@[expose] public section

/-!
# The relative criterion for operators vanishing on the weight quotients
-/

noncomputable section

namespace SharpPeriods.AdmissibleGraded

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative Split)
open AdmissibleWeights

structure Result {l : ℕ} (N : Module.End R V) (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ) : Prop where
  criterion : (∃ H, Relative N W c H) ↔ Drops N W c
  formula : ∀ H, Relative N W c H ↔ Drops N W c ∧ H=level W c
  spaced : Spaced c → Relative N W c (level W c)
  zero : N = 0 → Relative N W c (level W c)

theorem result {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
    (h : Chain N W c) (g : Trivial N W) : Result N W c where
  criterion := ⟨fun ⟨_,e⟩ => drops h e g,fun a => ⟨_,relative h a⟩⟩
  formula _ := ⟨fun e => ⟨drops h e g,identical h e g⟩,fun ⟨a,b⟩ => b ▸ relative h a⟩
  spaced s := relative h (spaced h s g)
  zero z := relative h (simple z)

structure Claims : Prop where
  graded : ∀ {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {l : ℕ}
    {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ},
    Chain N W c → Trivial N W → Result N W c
  parity : ∀ {l : ℕ} {c : Fin l → ℤ}, StrictMono c → ∀ u : ℤ, (∀ i,(c i)%2=u%2) → Spaced c
  nonsplit : Plane.N^2=0 ∧ Trivial Plane.N Plane.W ∧ ¬ Split Plane.N Plane.W
  gap : ∀ d : ℤ, 0≤d → ((∃ H,Relative Plane.N Plane.W (Plane.center d) H) ↔ 2≤d)

theorem verified : Claims :=
  ⟨@result, @parity, ⟨Plane.nil,Plane.grade,Plane.nonsplit⟩,fun _ => Plane.exact_gap⟩

end SharpPeriods.AdmissibleGraded
