module

public import PeriodGeometry.Fundamental

@[expose] public section

/-! # Fundamental matrices along a single coordinate -/

noncomputable section
set_option autoImplicit false
open SharpLN.LN SharpPeriods.Exponential Matrix Set

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U : Set (Space n)} (j : Fin n) (A : Space n → Mat r)

def Axis (U : Set (Space n)) (F : Space n → Mat r) := HolMat F U ∧
  (∀ x ∈ U, dm j F x = A x * F x) ∧ ∀ x ∈ U, F (ray j x 0) = 1

variable {j A} (ho : IsOpen U) (hs : Stable j U) (hA : HolMat A U)

include ho hs hA in
theorem axis_exists : ∃ F, Axis j A U F := by
  have e (i : Fin r) : HolVec (fun _ => (1:Mat r).col i) U := fun _ _ _ => analyticAt_const
  choose X hX h₁ h₂ using fun i => solve_axis ho hs hA (e i)
  refine ⟨fun x a b => X b x a,fun a b => hX b a,fun x hx => ?_,fun x hx => ?_⟩
  · ext a b
    exact congrFun (h₁ b x hx) a
  · ext a b
    exact congrFun (h₂ b (ray j x 0) (hs.zero hx) (by simp [ray_eval])) a

variable {F G : Space n → Mat r} (hF : Axis j A U F) (hG : Axis j (fun x => -(A x)ᵀ) U G)

include hs hF hG in
theorem axis_inverse {x : Space n} (hx : x ∈ U) : (G x)ᵀ * F x = 1 := by
  let H := fun x => (G x)ᵀ * F x
  have hH : HolMat H U := hG.1.transpose.mul hF.1
  have he (x) (hx : x ∈ U) : dm j H x = 0 := by
    rw [show H = _ from rfl,dm_mul hG.1.transpose hF.1 hx,dm_transpose,hF.2.1 x hx,hG.2.1 x hx]
    simp [transpose_mul,mul_assoc]
  have hh : H x = H (ray j x 0) := by
    ext a b
    have hd : EqOn (direction j (fun y => H y a b)) (fun _ => 0) U :=
      fun _ hy => congrArg (fun M : Mat r => M a b) (he _ hy)
    have h := primitive_direction hs (hH a b) hx
    rw [primitive_congr hs hd hx] at h
    exact sub_eq_zero.mp (by simpa [primitive,lineMean] using h.symm)
  simpa only [H,hF.2.2 x hx,hG.2.2 x hx,transpose_one,mul_one] using hh

variable (Y : Space n → Vector r)

def Conserved (j : Fin n) (A : Space n → Mat r) (U : Set (Space n)) :=
  ∀ W, HolVec W U → Equation U j (fun x => -(A x)ᵀ) W →
    ∀ x ∈ U, W x ⬝ᵥ Y x = W (ray j x 0) ⬝ᵥ Y (ray j x 0)

include hs hF hG in
theorem recover (h : Conserved Y j A U) {x : Space n} (hx : x ∈ U) :
    Y x = F x *ᵥ Y (ray j x 0) := by
  have he : (G x)ᵀ *ᵥ Y x = (G (ray j x 0))ᵀ *ᵥ Y (ray j x 0) := by
    funext a
    refine h (fun z => (G z).col a) (fun b => hG.1 b a) ?_ x hx
    exact fun y hy => congrArg (fun M : Mat r => M.col a) (hG.2.1 y hy)
  rw [hG.2.2 x hx,transpose_one,one_mulVec] at he
  have hd := congrArg (fun v => F x *ᵥ v) he
  rwa [mulVec_mulVec,mul_eq_one_comm.mp (axis_inverse hs hF hG hx),one_mulVec] at hd

end SharpPeriods.Horizontal


end

/-!
## Recovering an analytic solution from conserved pairings

Successively adjoin coordinates to the origin. The analytic
extension at each stage only has to agree on the corresponding
coordinate subspace. No regularity of the input function or
flatness of the coefficient matrix is needed.
-/

noncomputable section
set_option autoImplicit false
open SharpLN.LN SharpPeriods.Exponential Matrix Set

namespace SharpPeriods.Horizontal

variable {n r : ℕ} {U : Set (Space n)} {A : Fin n → Space n → Mat r} {Y : Space n → Vector r}
    (ho : IsOpen U) (hs : ∀ i, Stable i U) (hA : ∀ i, HolMat (A i) U)
    (h : ∀ i, Conserved Y i (A i) U)

include ho hs hA h in
theorem by_axes : Section U A Y := by
  choose F hF using fun i => axis_exists ho (hs i) (hA i)
  have hd (i) : HolMat (dual A i) U := fun a b x hx => (hA i b a x hx).neg
  choose G hG using fun i => axis_exists ho (hs i) (hd i)
  have hY (i) : EqOn Y (fun x => F i x *ᵥ Y (ray i x 0)) U :=
    fun x hx => recover (hs i) (hF i) (hG i) Y (h i) hx
  have extend (S : Finset (Fin n)) : ∃ V : Space n → Vector r, HolVec V U ∧
      ∀ x ∈ U, (∀ i, i ∉ S → x i = 0) → Y x = V x := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => Y 0,fun _ _ _ => analyticAt_const,fun x _ hx => ?_⟩
      exact congrArg Y (funext fun i => hx i (by simp))
    | insert i S _ ih =>
      obtain ⟨V,hV,hv⟩ := ih
      refine ⟨_,(hF i).1.act (hV.reset (hs i)),fun x hx he => ?_⟩
      refine (hY i hx).trans (congrArg _ (hv _ ((hs i).zero hx) fun k hk => ?_))
      by_cases hki : k = i
      · subst k
        simp [ray_eval]
      · rw [ray_off _ _ _ hki]
        exact he k (by simp [hki,hk])
  obtain ⟨V,hV,he⟩ := extend Finset.univ
  have ha : HolVec Y U := fun j => AnalyticOnNhd.congr ho (hV j) fun x hx =>
    (congrFun (he x hx (by simp)) j).symm
  refine ⟨ha,fun i x hx => ?_⟩
  rw [dv_congr ho (hY i) hx,dv_act (hF i).1 (ha.reset (hs i)) hx,
    dv_reset ha (hs i) hx,mulVec_zero,add_zero,(hF i).2.1 x hx,← mulVec_mulVec]
  exact congrArg (fun v => A i x *ᵥ v) (hY i hx).symm

end SharpPeriods.Horizontal
