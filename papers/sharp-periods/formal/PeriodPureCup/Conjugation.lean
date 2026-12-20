module

public import PeriodPureCup.Pairing

@[expose] public section

/-! # Coefficient projection and conjugation of singular cup products. -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureCup
open Cycles.Chains Cycles.Transport RelativeBetti
variable {X : TopCat.{0}} {n : ℕ}

def post (r : ℂ →+ ℂ) (f : Raw X n) : Raw X n := fun σ => r (f σ)

theorem dpost (r : ℂ →+ ℂ) (f : Raw X n) : diff (post r f)=post r (diff f) := by
  funext σ
  unfold diff post
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases neg_one_pow_eq_or ℂ i.val with h|h <;> simp [sign,h]

abbrev action (r : ℂ →+ ℂ) : V X n →+ V X n := Scalar.post (P X) n r

theorem action_eval (r : ℂ →+ ℂ) (x : V X n) (z : HZ (P X) n) :
    action r x (inc (P X) n z)=r (x (inc (P X) n z)) := Scalar.post_apply (P X) n r x z

theorem Reads.post {f : Raw X (n+1)} {x : V X (n+1)} (h : Reads f x) (r : ℂ →+ ℂ) :
    Reads (post r f) (action r x) := by
  obtain ⟨g,hg⟩ := DeligneRational.onto ∅ (n+1) x
  have a := h.sub (evaluation g)
  rw [hg,sub_self] at a
  obtain ⟨t,ht⟩ := (exact_iff _).mp a
  let w := Scalar.liftCocycle (P X) (n+1) r g
  have b : scalar w=PureCup.post r (scalar g) := funext (DeligneRational.simplex ∅ _ r g)
  have u : Reads (PureCup.post r (scalar g)) (action r x) := by
    have e : action r (DeligneRational.functional ∅ (n+1) g)=DeligneRational.functional ∅ (n+1) w :=
      Scalar.post_cls (P X) (n+1) r g
    rw [←b,←hg,e]
    exact evaluation w
  have k : Reads (PureCup.post r f - PureCup.post r (scalar g)) 0 := by
    refine (exact_iff _).mpr ⟨PureCup.post r t,?_⟩
    rw [dpost,ht]
    exact funext fun _ => map_sub r _ _
  simpa only [sub_add_cancel,zero_add] using k.add u

abbrev conj := DeligneRational.operator
def conjugation (X : TopCat.{0}) (n : ℕ) : RationalHodge.Anti (V X n) (V X n) where
  toFun := action conj
  map_add' := map_add _
  map_smul' s v := by
    apply RelativeBetti.ext _ _ RelativeBetti.C
    intro z
    rw [action_eval,LinearMap.smul_apply,LinearMap.smul_apply,action_eval]
    exact star_mul' _ _

theorem real [Module.Finite ℤ (HZ (P X) n)] :
    conjugation X n=RationalHodge.conjugate (RelativeBetti.full (P X) n) := by
  apply (RationalHodge.real_structure (RelativeBetti.full (P X) n)).choose_spec.2
  intro x hx
  apply RelativeBetti.ext _ _ RelativeBetti.C
  intro z
  obtain ⟨a,ha⟩ := hx z
  change (a:ℂ)=_ at ha
  change action conj x _ = _
  rw [action_eval,←ha]; exact star_intCast _

theorem reality (x y : V X 1) :
    conjugation X 2 (cup X x y)=cup X (conjugation X 1 x) (conjugation X 1 y) := by
  obtain ⟨f,hf⟩ := exists_rep x
  obtain ⟨g,hg⟩ := exists_rep y
  refine unique ((reads hf hg).post conj) ?_
  have e : post conj (prod f g)=prod (post conj f) (post conj g) := funext fun _ => star_mul' _ _
  rw [e]
  exact reads (hf.post conj) (hg.post conj)

end SharpPeriods.PureCup
