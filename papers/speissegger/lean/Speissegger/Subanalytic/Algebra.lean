module

public import Speissegger.Prepare.Kernel
public import Speissegger.Prepare.Powers

@[expose] public section

/-!
# A local algebra for restricted analytic functions

The ultrafilter chooses an asymptotic regime. Identities valid in the
coarser filter hold on whole regions. The algebra will be instantiated
both by expressions independent of the last variable and by the
prepared base functions of the scalar problem.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.Subanalytic

structure Place (X : Type) where
  u : Ultrafilter X
  l : Filter X
  le : ↑u ≤ l

variable {X : Type} {p : Place X}

instance : p.l.NeBot := Filter.NeBot.mono (inferInstance : (p.u : Filter X).NeBot) p.le

structure Algebra (p : Place X) where
  mem : (X → ℝ) → Prop
  congr {f g} : mem f → f =ᶠ[p.l] g → mem g
  const (a : ℝ) : mem (fun _ => a)
  add {f g} : mem f → mem g → mem (f+g)
  mul {f g} : mem f → mem g → mem (f*g)
  div {f g} : mem f → mem g → mem (f/g)
  power {f} : mem f → ∀ q : ℚ, mem (fun x => |f x|^(q:ℝ))
  comp {ι : Type} [Fintype ι] {f : X → ι → ℝ} {a : ι → ℝ} {F : (ι → ℝ) → ℝ} :
    (∀ i, mem (fun x => f x i)) → Tendsto f p.l (𝓝 a) → AnalyticAt ℝ F a → mem (F ∘ f)
  positive {f} : mem f → (∀ᶠ x in p.u, 0 < f x) → ∀ᶠ x in p.l, 0 < f x
  zero {f} : mem f → f =ᶠ[p.u] 0 → f =ᶠ[p.l] 0

namespace Algebra
variable (K : Algebra p) {f g : X → ℝ}

theorem neg (h : K.mem f) : K.mem (-f) :=
  K.congr (K.mul (K.const (-1)) h) (.of_forall fun _ => neg_one_mul _)

theorem sub (h : K.mem f) (k : K.mem g) : K.mem (f-g) := by
  rw [sub_eq_add_neg]
  exact K.add h (K.neg k)

theorem abs (h : K.mem f) : K.mem (fun x => |f x|) := by simpa using K.power h 1

theorem inv (h : K.mem f) : K.mem (fun x => (f x)⁻¹) :=
  K.congr (K.div (K.const 1) h) (.of_forall fun _ => one_div _)

theorem pow (h : K.mem f) (n : ℕ) : K.mem (fun x => f x^n) := by
  induction n with
  | zero => simpa using K.const 1
  | succ n ih => exact K.congr (K.mul ih h) (.of_forall fun _ => (pow_succ ..).symm)

theorem root (h : K.mem f) (n : ℕ) : K.mem (fun x => |f x|^(n:ℝ)⁻¹) := by
  simpa only [Rat.cast_inv,Rat.cast_natCast] using K.power h (n:ℚ)⁻¹

theorem sum {ι : Type} (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, K.mem (f i)) :
    K.mem (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using K.const 0
  | @insert i t hi ih =>
    have ht := K.add (hf i (Finset.mem_insert_self ..))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact K.congr ht (.of_forall fun x => (Finset.sum_insert (f := fun j => f j x) hi).symm)

theorem lt (h : K.mem f) (k : K.mem g) (he : ∀ᶠ x in p.u, f x < g x) :
    ∀ᶠ x in p.l, f x < g x :=
  (K.positive (K.sub k h) (he.mono fun _ e => sub_pos.mpr e)).mono fun _ e => sub_pos.mp e

theorem eq (h : K.mem f) (k : K.mem g) (he : f =ᶠ[p.u] g) : f =ᶠ[p.l] g :=
  (K.zero (K.sub h k) (he.mono fun _ e => sub_eq_zero.mpr e)).mono fun _ e => sub_eq_zero.mp e

theorem nz (h : K.mem f) (hn : ∀ᶠ x in p.u, f x ≠ 0) : ∀ᶠ x in p.l, f x ≠ 0 :=
  (K.positive (K.abs h) (hn.mono fun _ h => abs_pos.mpr h)).mono fun _ h => abs_pos.mp h

theorem either (h : K.mem f) : f =ᶠ[p.l] 0 ∨ ∀ᶠ x in p.l, f x ≠ 0 := by
  by_cases hn : f =ᶠ[p.u] 0
  · exact .inl (K.zero h hn)
  exact .inr (K.nz h (Ultrafilter.eventually_not.mpr hn))

theorem lift (h : K.mem f) {a : ℝ} (ht : Tendsto f p.u (𝓝 a)) : Tendsto f p.l (𝓝 a) :=
  tendsto_order.mpr ⟨fun b hb => K.lt (K.const b) h ((tendsto_order.mp ht).1 b hb),
    fun b hb => K.lt h (K.const b) ((tendsto_order.mp ht).2 b hb)⟩

theorem finite_limit (h : K.mem f) {c : ℝ} (hc : ∀ᶠ x in p.u, |f x| ≤ c) :
    ∃ a, Tendsto f p.l (𝓝 a) := by
  have he : Icc (-c) c ∈ p.u.map f := hc.mono fun _ h => abs_le.mp h
  obtain ⟨a,_,ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ he
  exact ⟨a,K.lift h ha⟩

theorem divided (h : K.mem f) (k : K.mem g) (he : ∀ᶠ x in p.u, |g x| ≤ |f x|) :
    ∃ a, Tendsto (fun x => g x / f x) p.l (𝓝 a) := by
  apply K.finite_limit (K.div k h) (c := 1)
  filter_upwards [he] with x h
  by_cases hn : f x = 0
  · simp [hn]
  rwa [Pi.div_apply,abs_div,div_le_one (abs_pos.mpr hn)]

end Algebra
end Speissegger.Subanalytic
