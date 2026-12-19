module

public import PeriodBundle.Logarithmic
public import PeriodDescent.Readout

@[expose] public section

/-!
# Pushing horizontal germs to an ordinary principal equation
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Horizontal differentiation in implicit étale parameters
-/

section Inverse

open SharpLN.LN Boxes AlgebraicChart Horizontal Matrix MvPolynomial

variable {n a : ℕ} {A : Affine n a} (D : A.Disc)

def centerProj (z : Space n) (i : Fin n) := (z (D.order.symm i) - A.u D.center (D.order.symm i)) / D.ρ

def unscale := D.lift ∘ centerProj D

def neighborhood := centerProj D ⁻¹' polydisc n 32

theorem centerProj_analytic (z : Space n) : AnalyticAt ℂ (centerProj D) z :=
  AnalyticAt.pi fun _ => ((proj_analytic _ _).sub analyticAt_const).div analyticAt_const D.scale_ne

theorem neighborhood_open : IsOpen (neighborhood D) :=
  Cover.disc_open.preimage (continuous_iff_continuousAt.mpr fun z => (centerProj_analytic D z).continuousAt)

theorem neighborhood_mem : A.u D.center ∈ neighborhood D := by
  intro i
  simp [centerProj]

theorem unscale_analytic {z : Space n} (hz : z ∈ neighborhood D) : AnalyticAt ℂ (unscale D) z :=
  (D.selector.analytic _ hz).comp (centerProj_analytic D z)

theorem unscale_into {z : Space n} (hz : z ∈ neighborhood D) : unscale D z ∈ A.part := D.into hz

theorem unscale_left {x : Space (n+a)} (hx : x ∈ A.part) (hi : x ∈ D.inner) : unscale D (A.u x) = x :=
  D.lift_coordinate hx hi

theorem unscale_right {z : Space n} (hz : z ∈ neighborhood D) : A.u (unscale D z) = z := by
  funext i
  rw [unscale,Function.comp_apply,D.coord hz,centerProj,Equiv.symm_apply_apply,mul_div_cancel₀ _ D.scale_ne]
  abel

def plane (n a : ℕ) : Space n →L[ℂ] Space (n+a) :=
  ContinuousLinearMap.pi (Fin.append (fun i => ContinuousLinearMap.proj i) 0)

theorem evaluate_unscale {z : Space n} (hz : z ∈ neighborhood D) :
    evaluate A.eqs (unscale D z) = plane n a z := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    simp only [plane,ContinuousLinearMap.pi_apply,Fin.append_left]
    exact congrFun (unscale_right D hz) i
  | right i =>
    simp only [plane,ContinuousLinearMap.pi_apply,Fin.append_right]
    exact (unscale_into D hz).2 i

theorem plane_single (i : Fin n) : plane n a (Pi.single i 1) = Pi.single (i.castAdd a) 1 := by
  ext j
  induction j using Fin.addCases with
  | left j => simp [plane,Pi.single_apply,(Fin.castAdd_injective n a).eq_iff]
  | right j =>
    have hn : j.natAdd n ≠ i.castAdd a := by intro h; have := congrArg Fin.val h; simp at this; omega
    simp [plane,hn]

theorem unscale_direction {z : Space n} (hz : z ∈ neighborhood D) (i : Fin n) :
    direction i (unscale D) z = A.tangent i (unscale D z) := by
  have he : (evaluate A.eqs ∘ unscale D) =ᶠ[𝓝 z] plane n a :=
    ((neighborhood_open D).eventually_mem hz).mono fun _ h => evaluate_unscale D h
  have h := DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℂ)) (Pi.single i 1)
  rw [fderiv_comp z (evaluate_analytic _ _).differentiableAt (unscale_analytic D hz).differentiableAt,
    ContinuousLinearMap.comp_apply,evaluate_derivative,ContinuousLinearMap.fderiv,plane_single] at h
  unfold Affine.tangent
  rw [← h,mulVec_mulVec,nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
    (A.nonsingular _ (unscale_into D hz).1)),one_mulVec]
  rfl

end Inverse

/-!
## Pushing horizontal germs to an ordinary principal equation
-/

section Germs

open SharpLN.LN Boxes AlgebraicChart Horizontal Matrix Exponential Continuation

variable {n a r : ℕ} (A : Affine n a)

abbrev LocalCoeffs (n a r : ℕ) := Fin n → Space (n+a) → Mat r

def partialAt (f : Space (n+a) → ℂ) (i : Fin n) (x : Space (n+a)) := fderiv ℂ f x (A.tangent i x)

def Solves (Y : LocalCoeffs n a r) (U : Set (Space (n+a))) (X : Space (n+a) → Horizontal.Vector r) : Prop :=
  HolVec X (A.part ∩ U) ∧ ∀ x ∈ A.part ∩ U, ∀ i j,
    partialAt A (fun t => X t j) i x = (Y i x *ᵥ X x) j

def Germs (Y : LocalCoeffs n a r) {α : Type*} [TopologicalSpace α] (p : α → Space (n+a)) (w : α → Horizontal.Vector r) :=
  ∀ t, ∃ U, IsOpen U ∧ p t ∈ U ∧ ∃ X, Solves A Y U X ∧ ∀ᶠ y in 𝓝 t, w y = X (p y)

def lifted (B : Ordinary n r) : LocalCoeffs n a r := fun i x => B.left i (A.u x)

variable {A} {B : Ordinary n r} (D : A.Disc) {X : Space (n+a) → Horizontal.Vector r} {U : Set (Space (n+a))}

theorem push_section {W : Set (Space n)} (hw : W ⊆ neighborhood D) (hm : MapsTo (unscale D) W U)
    (h : Solves A (lifted A B) U X) : Section W B.left (X ∘ unscale D) := by
  have hi : MapsTo (unscale D) W (A.part ∩ U) := fun _ hx => ⟨unscale_into D (hw hx),hm hx⟩
  refine ⟨fun t z hz => (h.1 t _ (hi hz)).comp (unscale_analytic D (hw hz)),fun i z hz => ?_⟩
  funext t
  have hd := DFunLike.congr_fun (fderiv_fun_comp z (h.1 t _ (hi hz)).differentiableAt
    (unscale_analytic D (hw hz)).differentiableAt) (Pi.single i 1)
  change dv i (X ∘ unscale D) z t = fderiv ℂ (fun y => X y t) _ (direction i (unscale D) z) at hd
  have eqn := h.2 _ (hi hz) i t
  rw [lifted,unscale_right D (hw hz)] at eqn
  rw [hd,unscale_direction D (hw hz) i]
  exact eqn

theorem Germs.push {α : Type*} [TopologicalSpace α] {p : α → Space (n+a)} (hp : Continuous p)
    (hm : ∀ t, p t ∈ A.part) (hb : ∀ t, A.u (p t) ∈ B.base) {w : α → Horizontal.Vector r}
    (h : Germs A (lifted A B) p w) : HorizontalGerms B (A.u ∘ p) w := by
  intro t
  obtain ⟨U,ho,hu,X,hX,hv⟩ := h t
  obtain ⟨S,hs⟩ := A.disc_exists (hm t)
  have hz : A.u (p t) ∈ neighborhood S := hs ▸ neighborhood_mem S
  have hn : p t ∈ S.inner := hs ▸ S.center_inner
  have hl : unscale S (A.u (p t)) ∈ U := by rw [unscale_left S (hm t) hn]; exact hu
  let V := B.base ∩ neighborhood S ∩ interior (unscale S ⁻¹' U)
  have hh : A.u (p t) ∈ V := ⟨⟨hb t,hz⟩,mem_interior_iff_mem_nhds.mpr
    ((unscale_analytic S hz).continuousAt (ho.mem_nhds hl))⟩
  refine ⟨V,(B.isOpen.inter (neighborhood_open S)).inter isOpen_interior,fun _ h => h.1.1,hh,X ∘ unscale S,
    push_section S (fun _ h => h.1.2) (fun x h => show x ∈ unscale S ⁻¹' U from interior_subset h.2) hX,?_⟩
  filter_upwards [hv,hp.continuousAt (S.inner_open.mem_nhds hn)] with y h₁ h₂
  simp only [Function.comp_apply,unscale_left S (hm y) h₂,h₁]

end Germs

end
end SharpPeriods.Descent
