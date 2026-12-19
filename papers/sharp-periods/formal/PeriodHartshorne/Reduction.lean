module

public import PeriodDeRham.Completion
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Evaluation on tangent vectors

A point in a coefficient ring and a tuple of
derivations over that point evaluate algebraic
forms by determinants.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

variable (K A E : Type) [CommRing K] [CommRing A] [Algebra K A] [CommRing E] (n : ℕ)

structure Sample where
  point : A →+* E
  tangent : A → Fin n → E
  base : ∀ a, tangent (algebraMap K A a) = 0
  add : ∀ a b, tangent (a+b) = tangent a + tangent b
  mul : ∀ a b, tangent (a*b) = point a • tangent b + point b • tangent a

namespace Sample

variable {K A E n} (S : Sample K A E n)

def det (v : Word A n) := Matrix.detRowAlternating (S.tangent ∘ v)

theorem rule : letI := Module.compHom E S.point
    Rule K S.det := by
  let _ := Module.compHom E S.point
  let e := Matrix.detRowAlternating (n := Fin n) (R := E)
  have hu (v : Word A n) i a : S.tangent ∘ update v i a = update (S.tangent ∘ v) i (S.tangent a) := by
    funext j
    by_cases h : j = i <;> simp [h]
  change Rule K (fun v => e (S.tangent ∘ v))
  refine ⟨fun _ _ _ h he => e.map_eq_zero_of_eq _ (congrArg S.tangent h) he,
    fun _ i a h => e.map_coord_zero i ((congrArg S.tangent h).trans (S.base a)),?_,?_⟩
  · intro v i a b
    simp only [hu,S.add,AlternatingMap.map_update_add]
  · intro v i a b
    simp only [hu,S.mul,AlternatingMap.map_update_add,AlternatingMap.map_update_smul]
    rfl

def read : Omega K A n →+ E :=
  letI := Module.compHom E S.point
  S.rule.descend.toAddMonoidHom

theorem read_symbol (v : Word A n) : S.read (symbol K v) = S.det v := by
  let _ := Module.compHom E S.point
  exact S.rule.on_symbol v

theorem read_scale (a : A) (v : Omega K A n) : S.read (a • v) = S.point a * S.read v := by
  let _ := Module.compHom E S.point
  exact S.rule.descend.map_smul a v

theorem read_project (v : Raw A n) :
    S.read (project K A n v) = ∑ w ∈ v.support, S.point (v w) * S.det w := by
  simp only [project_sum,map_sum,read_scale,read_symbol]

theorem read_d (Q : Sample K A E (n+1)) (v : Raw A n) :
    Q.read (d K A n (project K A n v)) = ∑ w ∈ v.support, Q.det (Fin.cons (v w) w) := by
  simp only [project_sum,map_sum,d_term,read_symbol]

variable {B : Type} [CommRing B] [Algebra K B] (f : B →ₐ[K] A)

def comp : Sample K B E n where
  point := S.point.comp f.toRingHom
  tangent := S.tangent ∘ f
  base a := by rw [comp_apply,f.commutes,S.base]
  add a b := by simp only [comp_apply,map_add,S.add]
  mul a b := by simp only [comp_apply,map_mul,S.mul]; rfl

theorem natural (v : Omega K B n) : S.read (pull f n v) = (S.comp f).read v := by
  obtain ⟨w,rfl⟩ := symbol_surj K v
  simp only [project_sum,map_sum,pull_smul,pull_symbol,read_scale,read_symbol]
  rfl

theorem ext {S T : Sample K A E n} (hp : ∀ a, S.point a = T.point a)
    (ht : ∀ a i, S.tangent a i = T.tangent a i) : S = T := by
  cases S
  cases T
  simp only [Sample.mk.injEq]
  exact ⟨RingHom.ext hp,funext fun a => funext (ht a)⟩

end Sample

end SharpPeriods.DeRham

end

/-!
## Finite evaluations of formal forms

At a point killing the ideal, evaluation factors
through order one. Order two suffices to evaluate
the differential even on transverse vectors.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham.Sample

open Adic

variable {K A E : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing E]
    {n : ℕ} (S : Sample K A E n) (I : Ideal A)

def Along := ∀ a ∈ I, S.point a = 0

variable {I}

theorem zero_of_power (h : S.Along I) {v : Omega K A n} (hv : v ∈ power I _ 1) : S.read v = 0 := by
  rw [power,pow_one] at hv
  refine Submodule.smul_induction_on hv (fun a ha w _ => ?_) (fun u v hu hv => ?_)
  · rw [read_scale,h _ ha,zero_mul]
  · rw [map_add,hu,hv,add_zero]

theorem agree (h : S.Along I) {x : Completed K I n} {v w : Omega K A n}
    (hv : Lifts I 1 x v) (hw : Lifts I 1 x w) : S.read v = S.read w := by
  rw [← sub_eq_zero,← map_sub]
  exact S.zero_of_power h (hv.dif hw)

def evaluate (h : S.Along I) : Completed K I n →+ E where
  toFun x := S.read (approx I 1 x)
  map_zero' := (S.agree h (lifts I 1 _) (zero I 1)).trans (map_zero _)
  map_add' x y := (S.agree h (lifts I 1 _) ((lifts I 1 x).add (lifts I 1 y))).trans (map_add _ _ _)

theorem compute (h : S.Along I) {r : ℕ} {x : Completed K I n} {v : Omega K A n}
    (hr : 1 ≤ r) (hv : Lifts I r x v) : S.evaluate h x = S.read v :=
  S.agree h (lifts I 1 x) (hv.lower hr)

theorem scale (h : S.Along I) (a : A) (x : Completed K I n) :
    S.evaluate h (a • x) = S.point a * S.evaluate h x := by
  rw [S.compute h le_rfl ((lifts I 1 x).smul a),read_scale]
  rfl

theorem on_derivative (Q : Sample K A E (n+1)) (h : Q.Along I) {x : Completed K I n} {v : Omega K A n}
    (hv : Lifts I 2 x v) : Q.evaluate h (differentiate K I n x) = Q.read (d K A n v) :=
  Q.compute h le_rfl (d_lift hv)

variable {B : Type} [CommRing B] [Algebra K B] {J : Ideal B} (f : B →ₐ[K] A) (hf : J ≤ I.comap f)

include hf in
theorem along_comp (h : S.Along I) : (S.comp f).Along J :=
  fun a ha => h (f a) (hf ha)

theorem on_transfer (h : S.Along I) (x : Completed K J n) :
    S.evaluate h (transfer f hf n x) = (S.comp f).evaluate (S.along_comp f hf h) x := by
  rw [S.compute h le_rfl (pull_lift f hf (lifts J 1 x)),natural]
  rfl

end SharpPeriods.DeRham.Sample