module

public import PeriodDeRham.Completion

@[expose] public section

/-!
# Adic limits with a prescribed rate

A sequence whose successive increments vanish
modulo increasing ideal powers determines a
unique completed element.
-/

noncomputable section

set_option autoImplicit false

open scoped Classical

namespace SharpPeriods.DeRham.Adic

variable {A B M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [CommRing B] [AddCommGroup N] [Module B N]
    (I : Ideal A) (J : Ideal B) (r : ℕ)

def Vanishes (x : AdicCompletion I M) := AdicCompletion.eval I M r x = 0

def Agree (x y : AdicCompletion I M) := AdicCompletion.eval I M r x = AdicCompletion.eval I M r y

variable {I J r} {x y : AdicCompletion I M} {w : M}

theorem Vanishes.lifts (h : Vanishes I r x) : Lifts I r x 0 := (map_zero _).trans h.symm

theorem Lifts.vanishes (h : Lifts I r x w) (hw : w ∈ power I M r) : Vanishes I r x :=
  h.symm.trans ((Submodule.Quotient.mk_eq_zero _).mpr hw)

theorem Vanishes.lower (h : Vanishes I r x) {s : ℕ} (hs : s ≤ r) : Vanishes I s x :=
  (h.lifts.lower hs).vanishes (Submodule.zero_mem _)

theorem Agree.transfer (h : Agree I r x y) (hw : Lifts I r x w) : Lifts I r y w := hw.trans h

theorem Agree.lower (h : Agree I r x y) {s : ℕ} (hs : s ≤ r) : Agree I s x y :=
  (x.2 hs).symm.trans ((congrArg (AdicCompletion.transitionMap I M hs) h).trans (y.2 hs))

theorem agree_iff : Agree I r x y ↔ Vanishes I r (x-y) := by rw [Agree,Vanishes,map_sub,sub_eq_zero]

theorem eq_of_agree (h : ∀ r, Agree I r x y) : x = y := Subtype.ext (funext h)

theorem eq_zero (h : ∀ r, Vanishes I r x) : x = 0 := eq_of_agree (fun r => (h r).trans (map_zero _).symm)

variable (u : ℕ → AdicCompletion I M)

def Stable := ∀ n, Agree I n (u (n+1)) (u n)

variable {u}

theorem Stable.down (h : Stable u) {r n : ℕ} (he : r ≤ n) : Agree I r (u n) (u r) := by
  induction n,he using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ((h n).lower hn).trans ih

def Stable.limit (h : Stable u) : AdicCompletion I M :=
  ⟨fun n => (u n).val n,fun {_ n} he => ((u n).2 he).trans (h.down he)⟩

theorem Stable.agrees (h : Stable u) (r : ℕ) : Agree I r h.limit (u r) := rfl

theorem Stable.agrees_at (h : Stable u) {r n : ℕ} (he : r ≤ n) : Agree I r h.limit (u n) := (h.down he).symm

variable {s : ℕ} {f : M →+ N} (h : Respects I J s f)

theorem Respects.agrees (hu : Agree I (r+s) x y) : Agree J r (h.extend x) (h.extend y) := by
  have ht := lifts I (r+s) x
  exact (h.lifting ht).symm.trans (h.lifting (hu.transfer ht))

theorem Respects.vanishes (hu : Vanishes I (r+s) x) : Vanishes J r (h.extend x) :=
  (h.lifting hu.lifts).vanishes (by rw [map_zero]; exact Submodule.zero_mem _)

theorem Respects.limiting (hu : Stable u) (y : AdicCompletion J N)
    (he : ∀ n, Agree J n (h.extend (u (n+s))) y) : h.extend hu.limit = y :=
  eq_of_agree fun n => (h.agrees (hu.agrees (n+s))).trans (he n)

end SharpPeriods.DeRham.Adic

end

/-!
## Surjectivity for closed immersions

A surjection of coordinate rings induces a
surjection on each degree of completed forms
if the source ideal is the inverse image of
the target ideal.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham
open scoped Classical

namespace SharpPeriods.DeRham.Adic

variable {A B M N : Type} [CommRing A] [AddCommGroup M] [Module A M] [CommRing B] [AddCommGroup N] [Module B N]
    {I : Ideal A} {J : Ideal B} {f : M →+ N}

theorem Respects.surjective (h : Respects I J 0 f) (hs : Function.Surjective f)
    (hp : ∀ r y, y ∈ power J N r → ∃ x ∈ power I M r, f x = y) : Function.Surjective h.extend := by
  intro x
  obtain ⟨v,hv⟩ := hs (approx J 0 x)
  have hm (r : ℕ) : approx J (r+1) x - approx J r x ∈ power J N r :=
    ((lifts J (r+1) x).lower (Nat.le_succ r)).dif (lifts J r x)
  choose z hz he using fun r => hp r _ (hm r)
  let w (r : ℕ) := v + ∑ i ∈ Finset.range r, z i
  have step (r : ℕ) : w (r+1) = w r + z r := by simp only [w,Finset.sum_range_succ,add_assoc]
  have hw (r : ℕ) : f (w r) = approx J r x := by
    induction r with
    | zero => simpa only [w,Finset.range_zero,Finset.sum_empty,add_zero] using hv
    | succ r ih => rw [step,map_add,he,ih,add_sub_cancel]
  let u r := AdicCompletion.of I M (w r)
  have hu : Stable u := by
    intro r
    apply agree_iff.mpr
    refine ((of I _ (w (r+1))).sub (of I _ (w r))).vanishes ?_
    rw [step,add_sub_cancel_left]
    exact hz r
  refine ⟨hu.limit,h.limiting hu x fun n => ?_⟩
  have hx : Lifts J n (h.extend (u n)) (approx J n x) := by
    rw [← hw]
    exact h.lifting (of I _ (w n))
  exact hx.symm.trans (lifts J n x)

end SharpPeriods.DeRham.Adic

namespace SharpPeriods.FormalSmooth

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (hf : Function.Surjective f) (J : Ideal B) (n : ℕ)

include hf in
theorem onto : Function.Surjective (pull f n) := by
  intro u
  obtain ⟨w,rfl⟩ := symbol_surj K u
  let g := Function.surjInv hf
  have he (b : B) : f (g b) = b := Function.rightInverse_surjInv hf b
  refine ⟨∑ i ∈ w.support, g (w i) • symbol K (g ∘ i),?_⟩
  rw [project_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_smul,he,pull_symbol,show f ∘ (g ∘ i) = i from funext (fun j => he (i j))]

include hf in
theorem powers (r : ℕ) (y : Omega K B n) (hy : y ∈ Adic.power J _ r) :
    ∃ x ∈ Adic.power (J.comap f) _ r, pull f n x = y := by
  refine Submodule.smul_induction_on hy (fun b hb w _ => ?_) (fun u v hu hv => ?_)
  · have hm : ((J.comap f)^r).map f = J^r := by rw [Ideal.map_pow,Ideal.map_comap_of_surjective f hf]
    obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp (hm.symm ▸ hb)
    obtain ⟨x,hx⟩ := onto f hf n w
    exact ⟨a • x,Submodule.smul_mem_smul ha Submodule.mem_top,by rw [pull_smul,he,hx]⟩
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact ⟨a+b,Submodule.add_mem _ ha hb,map_add _ _ _⟩

include hf in
theorem surjective : Function.Surjective (transfer f (J := J) le_rfl n) :=
  (Adic.morphism (J := J) (f := f) le_rfl n).surjective (onto f hf n) (powers f hf J n)

end SharpPeriods.FormalSmooth