module

public import PeriodWeylExtension.Weyl

@[expose] public section

/-!
# Transport of integral relations to polynomials with module coefficients
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylExtension

open SpecializationCenter AlgebraicBundleGrowth

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
variable (delta : Bool)

theorem contains_single (J : Model P) (j : ℕ) :
    ∃ Q : Model (extend P delta), ∀ v ∈ J.L, single j v ∈ Q.L := by
  let t := J.finite.choose.image (single j)
  let Q := model (extend P delta) J.R J.generated t
  refine ⟨Q,fun v hv => J.induct (H := fun u => single j u ∈ Q.L) J.finite.choose_spec.2
    (by simp) ?_ ?_ ?_ ?_ hv⟩
  · intro a b ha hb
    rw [Finsupp.single_add]
    exact Q.L.add_mem ha hb
  · intro a ha b hb
    rw [← Finsupp.smul_single]
    exact Q.smul ha hb
  · intro i w hw
    rw [← lift_single, ← action_tail P delta]
    exact Q.stable _ _ hw
  · intro w hw
    exact mem_hull _ _ _ (Finset.mem_image.mpr ⟨w,hw,rfl⟩)

theorem op_tail (s : Expr K (Symbol n)) (p : ℕ) :
    (s.rename tail).op (extend P delta).action p = lift (s.op P.action p) := by
  rw [Expr.op_rename]
  induction s <;> simp [Expr.op, *]

def Divides (s : Expr K (Symbol n)) (v : M) : Prop :=
  ∃ J : Model P, ∀ᶠ p : ℕ in atTop, p.Prime → ∃ w ∈ J.L, s.op P.action p v = p • w

variable {P}

theorem divides_zero {s : Expr K (Symbol n)} {v : M} (h : ∀ᶠ p : ℕ in atTop, s.op P.action p v = 0) :
    Divides P s v := by
  obtain ⟨J,_⟩ := collect P ∅ ∅ ∅
  refine ⟨J,?_⟩
  filter_upwards [h] with p he _
  exact ⟨0,J.L.zero_mem,by rw [he,smul_zero]⟩

theorem Divides.add {s : Expr K (Symbol n)} {v w : M} (h : Divides P s v) (g : Divides P s w) :
    Divides P s (v+w) := by
  obtain ⟨J,hJ⟩ := h
  obtain ⟨Q,hQ⟩ := g
  obtain ⟨U,_,_,hu⟩ := collect P ∅ ∅ {J,Q}
  refine ⟨U,?_⟩
  filter_upwards [hJ,hQ] with p hv hw hp
  obtain ⟨a,ha,ea⟩ := hv hp
  obtain ⟨b,hb,eb⟩ := hw hp
  exact ⟨a+b, U.L.add_mem ((hu J (by simp)).2 ha) ((hu Q (by simp)).2 hb),
    by rw [map_add,ea,eb,smul_add]⟩

theorem suffices_single {s : Expr K (Symbol (n+1))}
    (h : ∀ j v, Divides (extend P delta) s (single j v)) : Vanishes (extend P delta) s := by
  intro v
  change Divides (extend P delta) s v
  induction v using Finsupp.induction_linear with
  | zero => exact divides_zero (.of_forall fun _ => map_zero _)
  | add _ _ ha hb => exact ha.add hb
  | single i v => exact h i v

theorem vanishes_tail {s : Expr K (Symbol n)} (hs : Vanishes P s) :
    Vanishes (extend P delta) (s.rename tail) := by
  refine suffices_single delta fun j v => ?_
  obtain ⟨J,hJ⟩ := hs v
  obtain ⟨Q,hQ⟩ := contains_single P delta J j
  refine ⟨Q,?_⟩
  filter_upwards [hJ] with p hp hh
  obtain ⟨w,hw,he⟩ := hp hh
  exact ⟨single j w,hQ _ hw,by rw [op_tail,lift_single,he,← Finsupp.smul_single]⟩

end SharpPeriods.WeylExtension
