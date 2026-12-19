module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import PeriodDeRham.Pullback

@[expose] public section

/-!
# Finite representatives of an adic completion

A representative at order r determines each
lower order. The additive operations pass to
representatives at any one order.
-/

noncomputable section

set_option autoImplicit false

open scoped Classical

namespace SharpPeriods.DeRham.Adic

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (I : Ideal A) (r : ℕ)

abbrev power (M : Type) [AddCommGroup M] [Module A M] (r : ℕ) : Submodule A M :=
  I^r • ⊤

def Lifts (x : AdicCompletion I M) (w : M) := (power I M r).mkQ w = AdicCompletion.eval I M r x

theorem exists_lift (x : AdicCompletion I M) : ∃ w, Lifts I r x w :=
  (power I M r).mkQ_surjective _

def approx (x : AdicCompletion I M) : M := (exists_lift I r x).choose

theorem lifts (x : AdicCompletion I M) : Lifts I r x (approx I r x) := (exists_lift I r x).choose_spec

theorem of (w : M) : Lifts I r (AdicCompletion.of I M w) w := rfl

theorem zero : Lifts I r (0 : AdicCompletion I M) 0 := by simp [Lifts]

variable {I r} {x y : AdicCompletion I M} {v w : M}

namespace Lifts

theorem lower (h : Lifts I r x v) {q : ℕ} (hq : q ≤ r) : Lifts I q x v :=
  (congrArg (AdicCompletion.transitionMap I M hq) h).trans (x.2 hq)

theorem dif (h : Lifts I r x v) (g : Lifts I r x w) : v-w ∈ power I M r :=
  (Submodule.Quotient.eq _).mp (h.trans g.symm)

theorem add (h : Lifts I r x v) (g : Lifts I r y w) : Lifts I r (x+y) (v+w) := by
  unfold Lifts at *
  rw [map_add,map_add,h,g]

theorem sub (h : Lifts I r x v) (g : Lifts I r y w) : Lifts I r (x-y) (v-w) := by
  unfold Lifts at *
  rw [map_sub,map_sub,h,g]

theorem smul (h : Lifts I r x v) (a : A) : Lifts I r (a • x) (a • v) := by
  unfold Lifts at *
  rw [map_smul,map_smul,h]

theorem sum {ι : Type} {s : Finset ι} {x : ι → AdicCompletion I M} {w : ι → M}
    (h : ∀ i ∈ s, Lifts I r (x i) (w i)) : Lifts I r (∑ i ∈ s, x i) (∑ i ∈ s, w i) := by
  unfold Lifts at *
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl h

theorem null (h : Lifts I r 0 v) : v ∈ power I M r :=
  (Submodule.Quotient.mk_eq_zero _).mp (h.trans (map_zero _))

end Lifts

theorem ext (h : ∀ r, ∃ w, Lifts I r x w ∧ Lifts I r y w) : x = y := by
  apply Subtype.ext
  funext r
  obtain ⟨w,hx,hy⟩ := h r
  exact hx.symm.trans hy

end SharpPeriods.DeRham.Adic

end

/-!
## Extending operators to completions

An additive map that loses at most s orders
of the ideal filtration defines a unique
operator respecting those finite reductions.
-/

noncomputable section

set_option autoImplicit false

open scoped Classical

namespace SharpPeriods.DeRham.Adic

variable {A B M N : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [CommRing B] [AddCommGroup N] [Module B N]
    (I : Ideal A) (J : Ideal B) (s : ℕ) (f : M →+ N)

def Respects := ∀ r, Set.MapsTo f (power I M (r+s)) (power J N r)

namespace Respects

variable {I J s f} (h : Respects I J s f)

include h in
theorem same {r : ℕ} {x : AdicCompletion I M} {v w : M} (hv : Lifts I (r+s) x v) (hw : Lifts I (r+s) x w) :
    (power J N r).mkQ (f v) = (power J N r).mkQ (f w) := by
  apply (Submodule.Quotient.eq _).mpr
  rw [← map_sub]
  exact h r (hv.dif hw)

def apply (x : AdicCompletion I M) : AdicCompletion J N :=
  ⟨fun r => (power J N r).mkQ (f (approx I (r+s) x)),fun {_ _} he =>
    h.same ((lifts I _ x).lower (Nat.add_le_add_right he s)) (lifts I _ x)⟩

theorem reads {r : ℕ} {x : AdicCompletion I M} {v : M} (hv : Lifts I (r+s) x v) :
    Lifts J r (h.apply x) (f v) := h.same hv (lifts I _ x)

def extend : AdicCompletion I M →+ AdicCompletion J N where
  toFun := h.apply
  map_zero' := ext (fun r => ⟨f 0,h.reads (zero I _),by rw [map_zero]; exact zero J r⟩)
  map_add' x y := by
    apply ext
    intro r
    have hx := lifts I (r+s) x
    have hy := lifts I (r+s) y
    refine ⟨_,h.reads (hx.add hy),?_⟩
    rw [map_add]
    exact (h.reads hx).add (h.reads hy)

theorem lifting {r : ℕ} {x : AdicCompletion I M} {v : M} (hv : Lifts I (r+s) x v) :
    Lifts J r (h.extend x) (f v) := h.reads hv

theorem unique (g : AdicCompletion I M → AdicCompletion J N)
    (hg : ∀ r x v, Lifts I (r+s) x v → Lifts J r (g x) (f v)) : g = h.extend := by
  funext x
  exact ext (fun r => ⟨_,hg r x _ (lifts I _ x),h.lifting (lifts I _ x)⟩)

theorem on_finite (v : M) : h.extend (AdicCompletion.of I M v) = AdicCompletion.of J N (f v) :=
  ext fun r => ⟨f v,h.lifting (of I _ v),of J r (f v)⟩

end Respects

end SharpPeriods.DeRham.Adic

end

/-!
## Loss of one order under exterior differentiation

The Leibniz rule lowers the ideal order by at most
one. Pullbacks that preserve the ideals lose none.
-/

noncomputable section

set_option autoImplicit false

open scoped Classical

namespace SharpPeriods.DeRham.Adic

variable {A B K M N : Type} [CommRing A] [CommRing B] [CommRing K] [Algebra K A] [Algebra K B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (I : Ideal A)

theorem power_mul (r : ℕ) : power I M (r+1) = I • power I M r := by
  unfold power
  rw [pow_succ',← Submodule.smul_assoc]
  rfl

theorem linear (f : M →ₗ[A] N) (r : ℕ) : Set.MapsTo f (power I M r) (power I N r) := by
  intro x hx
  refine Submodule.smul_induction_on hx (fun a ha w _ => ?_) (fun u v hu hv => ?_)
  · rw [map_smul]
    exact Submodule.smul_mem_smul ha Submodule.mem_top
  · rw [map_add]
    exact (power I N r).add_mem hu hv

theorem differential (n : ℕ) : Respects I I 1 (d K A n) := by
  intro r
  induction r with
  | zero => simp [power]
  | succ r ih =>
    intro z hz
    rw [power_mul] at hz
    refine Submodule.smul_induction_on hz (fun a ha w hw => ?_) (fun u v hu hv => ?_)
    · rw [leibniz]
      refine (power I _ (r+1)).add_mem ?_ (linear I (wedge K a n) (r+1) hw)
      rw [power_mul]
      exact Submodule.smul_mem_smul ha (ih hw)
    · rw [map_add]
      exact (power I _ (r+1)).add_mem hu hv

variable {I} {J : Ideal B} {f : A →ₐ[K] B}

theorem morphism (h : I ≤ J.comap f) (n : ℕ) : Respects I J 0 (pull f n) := by
  intro r
  have hp : I^r ≤ (J^r).comap f := by
    rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
    exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr h) r
  intro z hz
  refine Submodule.smul_induction_on hz (fun a ha w _ => ?_) (fun u v hu hv => ?_)
  · rw [pull_smul]
    exact Submodule.smul_mem_smul (show f a ∈ J^r from hp ha) Submodule.mem_top
  · rw [map_add]
    exact (power J _ r).add_mem hu hv

end SharpPeriods.DeRham.Adic

end

/-!
## The completed algebraic de Rham complex

The differential and pullbacks act on
Mathlib's adic completions. Exact identities
are verified on finite representatives.
-/

noncomputable section

set_option autoImplicit false

open Function
open scoped Classical

namespace SharpPeriods.DeRham

open Adic

variable (K : Type) {A B C : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] (I : Ideal A) (n : ℕ)

abbrev Completed := AdicCompletion I (Omega K A n)

def differentiate : Completed K I n →+ Completed K I (n+1) := (differential I n).extend

variable {K I n} {J : Ideal B} {H : Ideal C} (f : A →ₐ[K] B) (h : I ≤ J.comap f) (n : ℕ)

def transfer : Completed K I n →+ Completed K J n := (morphism h n).extend

variable {n}

theorem d_lift {u : Completed K I n} {v : Omega K A n} {r : ℕ}
    (hv : Lifts I (r+1) u v) : Lifts I r (differentiate K I n u) (d K A n v) :=
  (differential I n).lifting hv

theorem pull_lift {u : Completed K I n} {v : Omega K A n} {r : ℕ}
    (hv : Lifts I r u v) : Lifts J r (transfer f h n u) (pull f n v) :=
  (morphism h n).lifting hv

theorem differentiate_squared (u : Completed K I n) :
    differentiate K I (n+1) (differentiate K I n u) = 0 := by
  refine Adic.ext (fun r => ⟨0,?_,zero I _⟩)
  have he := d_lift (d_lift (lifts I (r+1+1) u))
  rwa [d_squared] at he

theorem commute (u : Completed K I n) :
    transfer f h (n+1) (differentiate K I n u) = differentiate K J n (transfer f h n u) := by
  refine Adic.ext (fun r => ?_)
  have hx := lifts I (r+1) u
  exact ⟨_,pull_lift f h (d_lift hx),by rw [pull_d]; exact d_lift (pull_lift f h hx)⟩

theorem transfer_id (u : Completed K I n) (he : I ≤ I.comap (AlgHom.id K A)) :
    transfer (AlgHom.id K A) he n u = u := by
  refine Adic.ext (fun r => ⟨_,?_,lifts I r u⟩)
  have hv := pull_lift (AlgHom.id K A) he (lifts I r u)
  rwa [pull_id] at hv

theorem transfer_comp (g : B →ₐ[K] C) (hg : J ≤ H.comap g) (he : I ≤ H.comap (g.comp f))
    (u : Completed K I n) : transfer (g.comp f) he n u = transfer g hg n (transfer f h n u) := by
  refine Adic.ext (fun r => ?_)
  have hv := lifts I r u
  exact ⟨_,pull_lift (g.comp f) he hv,by rw [pull_comp]; exact pull_lift g hg (pull_lift f h hv)⟩

theorem transfer_scale (u : Completed K I n) (a : A) : transfer f h n (a • u) = f a • transfer f h n u := by
  refine Adic.ext (fun r => ?_)
  have hv := lifts I r u
  exact ⟨_,pull_lift f h (hv.smul a),by rw [pull_smul]; exact (pull_lift f h hv).smul _⟩

theorem constant_scale (u : Completed K I n) (a : K) :
    differentiate K I n (algebraMap K A a • u) = algebraMap K A a • differentiate K I n u := by
  have he : wedge K (algebraMap K A a) n = 0 :=
    DeRham.ext K (fun v => (wedge_apply K _ v).trans (symbol_base K _ 0 a (by simp)))
  refine Adic.ext (fun r => ?_)
  have hv := lifts I (r+1) u
  exact ⟨_,d_lift (hv.smul _),by rw [leibniz,he,LinearMap.zero_apply,add_zero]; exact (d_lift hv).smul _⟩

end SharpPeriods.DeRham