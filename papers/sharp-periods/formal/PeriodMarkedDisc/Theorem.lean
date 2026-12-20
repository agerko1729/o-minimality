module

public import PeriodMarkedDisc.Canonical
public import PeriodMarkedDisc.Euler
public import PeriodMarkedDisc.Kummer

@[expose] public section

/-!
# Monodromy and the limit of the logarithmic Hodge step
-/

noncomputable section

namespace SharpPeriods.MarkedDisc

open Set Function Filter MarkedLine MarkedMotion
open RelativeBetti.Monodromy (left punctured parameter translate Lifted periodic)
open scoped Topology
set_option autoImplicit false


variable {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m)
variable {r : ℝ} (g : C(punctured r,S))
variable {f : Data n m} (p : Parts f) (h : p.Valid r) (e : Reads F g f)
open MarkedWeights
structure Result : Prop where
  period : ∀ v : left r,F.period ((AdmissibleBetti.turn v).map g.continuous)=Exponential.turn • p.order
  monodromy : ∀ v : left r,AdmissibleLog.normalized 2 1 (T F ((AdmissibleBetti.turn v).map g.continuous))=
    Exponential.turn • shear F (g (parameter r v)) p.order
  holomorphic : ∀ v : left r,AnalyticAt ℂ (limiting p v) 0 ∧
    IsCompl (bottom F (g (parameter r v))) (graph F (g (parameter r v)) (limiting p v 0))
  untwist : ∀ (u v : left r) (δ : Path (g (parameter r u)) (g (parameter r v))),
    Lifted (g.comp (parameter r)) u v δ →
    ((top F (g (parameter r u))).map (F.move δ).toLinearMap).map
      (1+(u.val/Exponential.turn) •
        AdmissibleLog.normalized 2 1 (T F ((AdmissibleBetti.turn v).map g.continuous)))=
      graph F (g (parameter r v)) (limiting p v (Complex.exp u.val))
  independent : ∀ {f' : Data n m} (a : Parts f'),a.Valid r → Reads F g f' →
    ∀ v : left r,limiting p v =ᶠ[𝓝 (0:ℂ)] limiting a v

theorem result (h : p.Valid r) (e : Reads F g f) : Result F g p :=
  ⟨around F g p h e,monodromy F g p h e,fun v => ⟨analytic p v,opposed F g p v 0⟩,
    fun _ _ => untwist F g p h e,fun a => agrees F g p h e a⟩

open CurveTest CurveTest.DiscGerm
open scoped CurveTest CurveTest.DiscGerm

structure Claims : Prop where
  expand : ∀ {f : ℂ → ℂ} {x : K},Rep x f → x≠0 → Nonempty (Factor f) ∧
    ∀ a : Factor f,euler.op x/x=inc a.coefficient ∧ HolomorphicGerm.origin a.coefficient=(a.order:ℂ)
  disc : ∀ {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m) {f : Data n m}
    (p : Parts f),∀ᶠ r in atBot,∀ g : C(punctured r,S),Reads F g f → Result F g p
  kummer : ∀ w : left 0,Kummer.family.period (Kummer.loop w) 0 0=Exponential.turn ∧
    ∀ d : ℕ,d≠0 → ¬ RelativeMonodromy.Split
      (AdmissibleLog.normalized 2 1 ((T Kummer.family (Kummer.loop w))^d)) (W Kummer.family (parameter 0 w))

theorem verified : Claims where
  expand e h := ⟨MarkedDisc.factor e.meromorphic (e.ne h),fun a => ⟨a.agrees e h,a.residue⟩⟩
  disc F _ p := p.valid.mono fun _ h g => result F g p h
  kummer w := ⟨Kummer.period w,Kummer.nonsplit w⟩


end SharpPeriods.MarkedDisc
