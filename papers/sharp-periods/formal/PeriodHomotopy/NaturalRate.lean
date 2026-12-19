module

public import PeriodHomotopy.Cartan

@[expose] public section

/-!
# The homotopy on completions

Every ideal power is preserved by contraction
and by its integral. The finite homotopy
formula can therefore be applied to compatible
reductions.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy

variable (K : Type) [CommRing K] {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

def next (I : Ideal B) : (n : ℕ) → Completed K I n.pred →+ Completed K I n
  | 0 => 0
  | n+1 => differentiate K I n

variable {K} {I : Ideal A} {J : Ideal B} {n r : ℕ}

theorem next_lifts {u : Completed K J n.pred} {v : Omega K B n.pred} (h : Adic.Lifts J (r+1) u v) :
    Adic.Lifts J r (next K J n u) (up K B n v) := by
  cases n with
  | zero => exact Adic.zero J r
  | succ n => exact d_lift h

theorem Tangent.preserves (F : Tangent K A B) (h : I ≤ J.comap F.point) (n : ℕ) :
    Adic.Respects I J 0 (F.interior n) := by
  intro r
  have hp : I^r ≤ (J^r).comap F.point := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) r
  intro z hz
  refine Submodule.smul_induction_on hz (fun a ha w _ => ?_) (fun u v hu hv => ?_)
  · rw [F.interior_scale]
    exact Submodule.smul_mem_smul (show F.point a ∈ J^r from hp ha) Submodule.mem_top
  · rw [map_add]
    exact (Adic.power J _ r).add_mem hu hv

namespace Motion

variable [Algebra ℂ B] (F : Motion K A B)

def Along (I : Ideal A) (J : Ideal B) := ∀ t, I ≤ J.comap (F.point t)

variable [Algebra ℂ K] [IsScalarTower ℂ K B] (hf : F.Along I J)

include hf in
theorem preserves (n : ℕ) : Adic.Respects I J 0 (F.operator n) := by
  intro r x hx
  refine (F.moment x).mem ((Adic.power J _ r).restrictScalars ℂ) fun t => ?_
  exact (F.tangent t).preserves (hf t) n r hx

def complete (n : ℕ) : Completed K I n →+ Completed K J n.pred := (F.preserves hf n).extend

theorem lifts {u : Completed K I n} {v : Omega K A n} (hv : Adic.Lifts I r u v) :
    Adic.Lifts J r (F.complete hf n u) (F.operator n v) := (F.preserves hf n).lifting hv

theorem homotopy (u : Completed K I n) :
    transfer (F.point 1) (hf 1) n u - transfer (F.point 0) (hf 0) n u =
      next K J n (F.complete hf n u) + (show Completed K J n from F.complete hf (n+1) (differentiate K I n u)) := by
  refine Adic.ext (fun r => ?_)
  have he := Adic.lifts I (r+1) u
  have h := he.lower (Nat.le_succ r)
  refine ⟨_,(pull_lift _ (hf 1) h).sub (pull_lift _ (hf 0) h),?_⟩
  rw [F.finite]
  exact (next_lifts (F.lifts hf he)).add (F.lifts hf (d_lift he))

theorem complete_scale (u : Completed K I n) (a : K) : F.complete hf n (a • u) = a • F.complete hf n u := by
  rw [← IsScalarTower.algebraMap_smul A a,← IsScalarTower.algebraMap_smul B a]
  refine Adic.ext (fun r => ?_)
  have h := Adic.lifts I r u
  exact ⟨_,F.lifts hf (h.smul _),by rw [F.scale]; exact (F.lifts hf h).smul _⟩

def linear (n : ℕ) : Completed K I (n+1) →ₗ[K] Completed K J n where
  toFun := F.complete hf (n+1)
  map_add' := (F.complete hf (n+1)).map_add
  map_smul' a x := F.complete_scale hf x a

end Motion
end SharpPeriods.Homotopy

end

/-!
## Naturality of contraction
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.Homotopy

variable {K A B C D : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D] {n : ℕ}

theorem pull_wedge (g : B →ₐ[K] D) (b : B) (u : Omega K B n) :
    pull g (n+1) (wedge K b n u) = wedge K (g b) n (pull g n u) := by
  induction u using induction with
  | h a v => simp only [map_smul,wedge_apply,pull_smul,pull_symbol,map_cons]
  | hadd x y hx hy => simp only [map_add,hx,hy]

theorem pull_raise (g : B →ₐ[K] D) (b : B) (u : Omega K B n.pred) :
    pull g n (raise K b n u) = raise K (g b) n (pull g n.pred u) := by
  cases n with
  | zero => simp [raise]
  | succ n => exact pull_wedge _ _ _

variable [Algebra ℂ K] [Algebra ℂ B] [Algebra ℂ D] [IsScalarTower ℂ K B] [IsScalarTower ℂ K D]

def pullLinear (g : B →ₐ[K] D) (n : ℕ) : Omega K B n →ₗ[ℂ] Omega K D n where
  toFun := pull g n
  map_add' := (pull g n).map_add
  map_smul' b x := by
    rw [← IsScalarTower.algebraMap_smul B b x,pull_smul,IsScalarTower.algebraMap_apply ℂ K B,AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply ℂ K D,IsScalarTower.algebraMap_smul,RingHom.id_apply]

variable (F : Motion K A B) (G : Motion K C D) (f : A →ₐ[K] C) (g : B →ₐ[K] D)

def Square := ∀ t, g.comp (F.point t) = (G.point t).comp f

namespace Square

variable {F G f g} (h : Square F G f g)

omit [Algebra ℂ K] [IsScalarTower ℂ K B] [IsScalarTower ℂ K D] in
include h in
theorem eqn (t : ℝ) (x : A) : g (F.point t x) = G.point t (f x) := DFunLike.congr_fun (h t) x

include h in
theorem speed (t : ℝ) (x : A) : g (F.speed x t) = G.speed (f x) t := by
  have hu := (F.curve x).map (g.restrictScalars ℂ).toLinearMap
  change Curve (fun t => g (F.point t x)) (fun t => g (F.speed x t)) at hu
  simp only [h.eqn] at hu
  exact congrFun (hu.unique (G.curve (f x))) t

omit [Algebra ℂ K] [IsScalarTower ℂ K B] [IsScalarTower ℂ K D] in
include h in
theorem transport (t : ℝ) (u : Omega K A n) : pull g n (F.transport n u t) = G.transport n (pull f n u) t := by
  rw [Motion.transport,Motion.transport,← pull_comp,h,pull_comp]

include h in
theorem word (v : Word A n) (t : ℝ) :
    pull g n.pred (F.contraction n (symbol K v) t) = G.contraction n (symbol K (f ∘ v)) t := by
  induction n with
  | zero => rw [F.contraction_empty,G.contraction_empty,map_zero]
  | succ n ih =>
    generalize he : v 0 = a
    generalize hy : Fin.tail v = w
    have hv : v = Fin.cons a w := by rw [← he,← hy,Fin.cons_self_tail]
    rw [hv,map_cons,F.contract_cons,G.contract_cons]
    change pull g n _ = _
    rw [map_sub,pull_smul,pull_raise,h.transport,pull_symbol,ih,h.eqn,h.speed]

include h in
theorem contraction (u : Omega K A n) (t : ℝ) :
    pull g n.pred (F.contraction n u t) = G.contraction n (pull f n u) t := by
  induction u using Homotopy.induction with
  | h a v => rw [F.contract_scale,pull_smul,pull_smul,G.contract_scale,h.word,pull_symbol,h.eqn]
  | hadd x y hx hy => simp only [Motion.add_contraction,map_add,hx,hy]

include h in
theorem operator (u : Omega K A n) : pull g n.pred (F.operator n u) = G.operator n (pull f n u) := by
  have he := (F.moment u).map (pullLinear g n.pred)
  change Moment (fun t => pull g n.pred (F.contraction n u t)) _ at he
  rw [funext (h.contraction u)] at he
  exact he.unique (G.moment _)

include h in
theorem completion {I : Ideal A} {J : Ideal B} {L : Ideal C} {R : Ideal D}
    (hF : F.Along I J) (hG : G.Along L R) (hf : I ≤ L.comap f) (hg : J ≤ R.comap g) (u : Completed K I n) :
    transfer g hg n.pred (F.complete hF n u) = G.complete hG n (transfer f hf n u) := by
  refine Adic.ext (fun r => ?_)
  have hu := Adic.lifts I r u
  exact ⟨_,pull_lift g hg (F.lifts hF hu),by rw [h.operator]; exact G.lifts hG (pull_lift f hf hu)⟩

end Square
end SharpPeriods.Homotopy