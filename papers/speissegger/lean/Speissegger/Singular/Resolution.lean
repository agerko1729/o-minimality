module

public import Speissegger.Singular.Basic
public import Speissegger.Prepare.Leading
public import Speissegger.Prepare.Rescale
public import Speissegger.Descent.Depress
public import Speissegger.Descent.Polynomial

@[expose] public section

/-!
# Preparation of the horizontal velocity

Induct on the multiplicity in the affine state. Translate by the
analytic centre that kills the penultimate coefficient. When the top
term does not dominate, the polynomial at the rescaled limit has
smaller multiplicity at every real point.
-/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Singular
open Prepare Terminal

variable {α : Type} {U : Generic α} {P Q : Point α → ℝ}

theorem resolve_order (k : ℕ) (D : State U) (y : ℝ) (A : Kernel U y)
    (ho : Descent.Order A.F A.p y k) (ht : Tendsto D.z U.tested (𝓝 y))
    {g : RealAt α} (hg : Factor U g)
    (hp : ∀ᶠ x in U.tested, P x = g (project x) * A.eval D.z x)
    (hq : Family U D.z y Q) : Resolved U P Q := by
  induction k using Nat.strong_induction_on generalizing D y g with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      have hh : A.value ≠ 0 := by simpa [Kernel.value,Kernel.frozen] using ho.active
      exact .inl ⟨D,y,ht,hq.quotient hg A hh hp⟩
    obtain ⟨T⟩ := ho.depress A.analytic (Nat.pos_of_ne_zero hk)
    let h := T.center ∘ A.β
    have hb : Bounded U h y := by
      simpa [T.value,h,Function.comp_def] using A.bounded.comp T.analytic_center
    let W := D.shift hb.factor
    have he := shift_back D hb.factor
    have hw : Tendsto W.z U.tested (𝓝 0) := by
      have hh := ht.sub (hb.tendsto.comp U.from_base)
      rw [sub_self] at hh
      exact hh.congr' ((D.shift_z hb.factor).mono fun _ e => e.symm)
    have hQ := hq.translate hb he
    let c := fun t i => T.coeff i (A.β t)
    have hc : Bounded U c 0 := by
      refine Bounded.pi fun i => ?_
      simpa [T.lower,c] using A.bounded.comp (T.analytic_coeff i)
    let B : Kernel U 0 := ⟨A.E,A.β,A.p,A.bounded,T.tail,T.analytic_tail⟩
    have hid : ∀ᶠ x in U.tested, P x = g (project x) *
        ((∑ i, c (project x) i * W.z x ^ i.val) + W.z x^k * B.eval W.z x) := by
      filter_upwards [hp,he,(B.inputs hw).eventually T.identity] with x hh h₁ h₂
      rw [hh]
      apply congrArg (g (project x) * ·)
      unfold Kernel.eval
      rw [h₁]
      exact h₂
    rcases Prepare.Scale.compare hc W.track with hdom | ⟨⟨S⟩⟩
    · let M := Mixed.leading B hc hw hdom
      have hu : M.value ≠ 0 := (Mixed.leading_value B hc hw hdom).symm ▸ T.unit
      have hP : Family U W.z 0 P :=
        (show Family U D.z y P from ⟨g,A,hg,hp⟩).translate hb he
      refine .inr ⟨⟨W,hw,hP,hQ,g,hg,k,M,hu,?_⟩⟩
      filter_upwards [hid,Mixed.leading_eval B hc hw hdom W.nonzero] with x e f
      rw [e,f,mul_assoc]
    let X := W.scale S.small.factor S.nz
    have hx : Tendsto X.z U.tested (𝓝 S.y) :=
      S.limit.congr' ((W.scale_z S.small.factor S.nz).mono fun _ h => h.symm)
    have he' := scale_back W S.small.factor S.nz
    have hpen (i : Fin k) (hi : i.val+1=k) : S.d i = 0 :=
      S.zero i (.of_forall fun t => by simp [c,T.penultimate i hi])
    have hf : (S.kernel B).frozen =ᶠ[𝓝 S.y] Descent.poly S.d B.value :=
      .of_forall (S.frozen B)
    obtain ⟨j,hj,hord⟩ := Descent.order_drop (F := (S.kernel B).F) (p := (S.kernel B).p)
      hf S.active hpen T.unit
    refine ih j hj X S.y (S.kernel B) hord hx (hg.mul (S.small.factor.pow k)) ?_
      (hQ.scale S.small he' _)
    filter_upwards [hid,S.identity B he'] with x e f
    rw [e,f,Pi.mul_apply,mul_assoc]

theorem resolve (D : State U) (y : ℝ) (ht : Tendsto D.z U.tested (𝓝 y))
    (hp : Family U D.z y P) (hq : Family U D.z y Q) (hn : ∀ᶠ x in U.tested, P x ≠ 0) :
    Resolved U P Q := by
  rcases hp.normalized ht with h | ⟨g,A,hg,_,ha,h⟩
  · obtain ⟨x,hx,hx'⟩ := ((h.and hn).filter_mono U.tested_le).exists
    exact (hx' hx).elim
  obtain ⟨k,hk⟩ := Descent.exists_order A.analytic ha
  exact resolve_order k D y A hk ht hg h hq

end Speissegger.Singular
