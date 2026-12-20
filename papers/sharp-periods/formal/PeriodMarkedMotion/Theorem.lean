module

public import PeriodMarkedMotion.Logs

@[expose] public section

/-!
# Transport of relative singular cohomology in a moving configuration
-/

noncomputable section

namespace SharpPeriods.MarkedMotion

open Set Function CategoryTheory Filter MarkedLine RelativeBetti
open scoped Topology
set_option autoImplicit false

variable {S : Type} [TopologicalSpace S] {n m : ℕ}

namespace Family
variable (F : Family S n m)

structure Result {x y : S} (γ : Path x y) : Prop where
  marked : ∀ j,F.move γ (eta (F.distinct x) j)=eta (F.distinct y) j
  logarithmic : ∀ i,F.move γ (omega (F.distinct x) i)=omega (F.distinct y) i-shift F y (F.period γ i)
  exponential : ∀ i j,Complex.exp (F.period γ i j)=F.ratio i j y/F.ratio i j x
  translated : ∀ A k,F.move γ (F.frame x A k)=F.frame y (F.period γ + A) k
  integral : ∀ (s : Cuts (F.distinct x)) (t : Cuts (F.distinct y)) i,
    ∃ k : Fin m → ℤ,F.move γ (s.normalized i)=t.normalized i+shift F y (fun j => (k j:ℂ))

theorem result {x y : S} (γ : Path x y) : F.Result γ :=
  ⟨F.constant γ 1 γ.target,F.transport γ,F.exponential γ,fun A => F.translated A γ,F.integral γ⟩

theorem horizontal_frame {X : Type} [TopologicalSpace X] (g : C(X,S)) (A : X → ArrayLog n m)
    (h : Continuous A) (e : ∀ z i j,Complex.exp (A z i j)=F.ratio i j (g z))
    {u v : X} (δ : Path u v) (k : Index n m) :
    F.move (δ.map g.continuous) (F.frame (g u) (A u) k)=F.frame (g v) (A v) k := by
  rw [translated,flat_log F g A h e δ,sub_add_cancel]

end Family

structure Claims : Prop where
  family : ∀ {S : Type} [TopologicalSpace S] {n m : ℕ} (F : Family S n m),
    F.space.Trivializes ∧ Local.Stable F.space ∧ ∀ {x y : S} (γ : Path x y),F.Result γ
  frame : ∀ {S X : Type} [TopologicalSpace S] [TopologicalSpace X] {n m : ℕ} (F : Family S n m)
    (g : C(X,S)) (A : X → ArrayLog n m),Continuous A →
    (∀ z i j,Complex.exp (A z i j)=F.ratio i j (g z)) →
    ∀ {u v : X} (δ : Path u v) k,
      F.move (δ.map g.continuous) (F.frame (g u) (A u) k)=F.frame (g v) (A v) k

theorem verified : Claims where
  family F := ⟨F.trivializes,F.stable,F.result⟩
  frame F g A h e _ _ δ := F.horizontal_frame g A h e δ


end SharpPeriods.MarkedMotion
