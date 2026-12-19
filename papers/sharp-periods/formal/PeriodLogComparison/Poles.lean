module

public import PeriodCoframe.Exterior
public import PeriodProper.Reverse
public import PeriodSpread.Theorem

@[expose] public section

/-!
# Localizing a normal crossings chart
-/

namespace SharpPeriods.LogComparison

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Monomial denominators in a normal crossings chart
-/

section Denominator

open Cartan Spread
open scoped Classical

variable {K R : Type} [Field K] [CommRing R] [Algebra K R] (P : Smooth K R)

def factor := ∏ i, P.weight i

def denominator (v : List P.Index) := (v.map P.weight).prod

theorem denominator_cons (i : P.Index) (v : List P.Index) :
    denominator P (i::v) = P.weight i * denominator P v := rfl

theorem denominator_append (u v : List P.Index) : denominator P (u++v) = denominator P u * denominator P v := by
  rw [denominator,List.map_append,List.prod_append]; rfl

theorem factor_word : ∀ n : ℕ, ∃ v, denominator P v = (factor P)^n := by
  have he : ∀ s : Finset P.Index, ∃ v, denominator P v = ∏ i ∈ s, P.weight i := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨[],rfl⟩
    | @insert a s ha ih =>
      obtain ⟨v,hv⟩ := ih
      exact ⟨a::v,by rw [denominator_cons,hv,Finset.prod_insert ha]⟩
  obtain ⟨u,hu⟩ := he Finset.univ
  intro n
  induction n with
  | zero => exact ⟨[],(pow_zero _).symm⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨v++u,by rw [denominator_append,hv,hu,pow_succ]; rfl⟩

def order (i : P.Index) : List P.Index → ℕ
  | [] => 0
  | j::v => order i v + if i=j ∧ j ∈ P.logarithmic then 1 else 0

def gradient (v : List P.Index) := fun i => (order P i v : R)

theorem leading (i : P.Index) (v : List P.Index) (h : i ∈ P.logarithmic) : order P i (i::v) ≠ 0 := by
  simp [order,h]

theorem weight_rate (i j : P.Index) : (P.vertical i).op (P.weight j) =
    P.weight j * (if i=j ∧ j ∈ P.logarithmic then 1 else 0) := by
  by_cases e : j ∈ P.logarithmic
  · by_cases hi : i=j <;> simp [Smooth.weight,P.vertical_param,e,hi]
  · simp [Smooth.weight,e,(P.vertical i).one]

theorem rate (v : List P.Index) (i : P.Index) :
    (P.vertical i).op (denominator P v) = denominator P v * gradient P v i := by
  induction v with
  | nil => simp [denominator,gradient,order,(P.vertical i).one]
  | cons j v ih =>
    rw [denominator_cons,(P.vertical i).product,ih,weight_rate]
    simp only [gradient,order,Nat.cast_add]
    split <;> simp only [Nat.cast_one,Nat.cast_zero] <;> ring

abbrev plain : Smooth K R := {P with logarithmic := ∅}

theorem weighted (i : P.Index) (a : R) : (P.vertical i).op a = P.weight i * ((plain P).vertical i).op a := by
  let D := (plain P).vertical i
  let f := RingHom.id R
  let W : Cross f :=
    { op := P.weight i • D.op
      product x y := by
        change P.weight i * D.op (x*y) = P.weight i * D.op x * y + x * (P.weight i * D.op y)
        rw [D.product]; ring }
  refine P.unique (Cross.fromTarget f (P.vertical i)) W (fun c => ?_) (fun j => ?_) a
  · change (P.vertical i).op _ = P.weight i * ((plain P).vertical i).op _
    rw [P.vertical_const,(plain P).vertical_const,mul_zero]
  · change (P.vertical i).op (P.x j) = P.weight i * ((plain P).vertical i).op ((plain P).x j)
    rw [P.vertical_param,(plain P).vertical_param]
    by_cases e : i=j <;> simp [plain,Smooth.weight,e]

theorem contraction (i : P.Index) (v : Form P.Index R) :
    act (P.vertical i) v = P.weight i • act ((plain P).vertical i) v :=
  funext fun _ => weighted P i _

end Denominator

/-!
## Exterior differentiation of cleared forms
-/

section Twist

open Cartan SharpPeriods.Coframe

variable {I J R S : Type} [Fintype I] [CommRing R] [CommRing S] (T : Cartan.Map I J R S)
  {D : Frame I R} {F : Frame J S} (h : T.Closed D F)

def twisted (D : Frame I R) (q : I → R) := exterior D - (raise q).toAddMonoidHom

omit [Fintype I] in
theorem twisted_apply (q : I → R) (w : Form I R) : twisted D q w = exterior D w - raise q w := rfl

omit [Fintype I] in
theorem ins_twisted (q : I → R) (w : Form I R) (i : I) :
    ins i (twisted D q w) + twisted D q (ins i w) = act (D i) w - q i • w := by
  simp only [twisted_apply,map_sub,ins_exterior,lower]
  abel

omit [Fintype I] in
theorem twisted_smul (q : I → R) (w : Form I R) (a : R) (h : ∀ i, (D i).op a = 0) :
    twisted D q (a • w) = a • twisted D q w := by rw [twisted_apply,exterior_const _ h,map_smul,twisted_apply,smul_sub]

include h in
theorem pull_gradient (a : R) {z : Form I R} (hz : Skew z) :
    T.pull (raise (grad D a) z) = raise (grad F (T.ring a)) (T.pull z) := by
  have hg : Skew (a • z) := (forms I R).smul_mem a hz
  have he := h.exterior hg
  rw [T.pull_smul,exterior_smul,exterior_smul,map_add,T.pull_smul,h.exterior hz] at he
  exact (add_right_cancel he).symm

theorem cancel_unit {a : S} (ha : IsUnit a) {x y : Form J S} (h : a • x = a • y) : x = y :=
  funext fun v => ha.mul_left_cancel (congrFun h v)

include h in
theorem cleared (a : R) (q : I → R) (hg : grad D a = a • q) (hu : IsUnit (T.ring a))
    {z : Form I R} (hz : Skew z) {w : Form J S} (he : T.pull z = T.ring a • w) :
    T.pull (twisted D q z) = T.ring a • exterior F w := by
  have ht : T.pull (raise q z) = raise (grad F (T.ring a)) w := by
    apply cancel_unit hu
    rw [← T.pull_smul,← LinearMap.smul_apply,← map_smul,← hg,pull_gradient T h a hz,he,map_smul]
  rw [twisted_apply,map_sub,← h.exterior hz,ht,he,exterior_smul]
  exact add_sub_cancel_left ..

end Twist

/-!
## Clearing finitely many coefficients of a logarithmic form
-/

section Clear

open Cartan Proper
open scoped Classical

variable {I J R S : Type} [Fintype I] [Fintype J] [CommRing R] [CommRing S]
  (T : Cartan.Map I J R S) (h : Reversible T) (hf : Function.Injective T.ring)

include h hf in
theorem injective : Function.Injective T.pull := by
  obtain ⟨g,hg,_⟩ := h.reverse
  intro x y he
  have hh := congrArg g.pull he
  simp only [pull_eq T,Cartan.Map.composition,hg,Cartan.Map.identity_pull] at hh
  exact funext fun t => hf (congrFun hh t)

theorem finite_indices : {v : List I | v.length ≤ Fintype.card I}.Finite := by
  refine (Set.finite_iUnion (fun k : Fin (Fintype.card I + 1) => finite_words (I := I) k.val)).subset ?_
  exact fun t ht => Set.mem_iUnion.mpr ⟨⟨t.length,Nat.lt_succ_of_le ht⟩,rfl⟩

include h hf in
theorem lift (q : R) (hq : Proper.Lifts T.ring q) (hu : IsUnit (2:S)) {w : Form J S} (hw : Skew w) :
    ∃ (n : ℕ) (z : Form I R), Skew z ∧ T.pull z = (T.ring q)^n • w := by
  obtain ⟨g,_,hg⟩ := h.reverse
  let v := g.pull w
  have hv : Skew v := g.skew hw
  obtain ⟨n,hn⟩ := (finite_indices.eventually_all.mpr fun t _ => hq.eventual (v t)).exists
  have he (t : List I) : ∃ z, T.ring z = (T.ring q)^n * v t := by
    by_cases e : t.length ≤ Fintype.card I
    · exact hn t e
    · exact ⟨0,by rw [map_zero,hv.vanish hu t (lt_of_not_ge e),mul_zero]⟩
  choose z hz using he
  have hs : Skew z := fun a b i j => hf (by rw [map_neg,hz,hz,hv a b i j,mul_neg])
  have ht : transfer T.ring z = (T.ring q)^n • v := funext hz
  refine ⟨n,z,hs,?_⟩
  rw [pull_eq,ht,Cartan.Map.pull_smul]
  change _ • (change T).pull (g.pull w) = _
  rw [Cartan.Map.composition,hg,Cartan.Map.identity_pull]
  rfl

end Clear

/-!
## Localizing a normal crossings chart
-/

section Chart

open Cartan Spread SharpPeriods.Lattice
open scoped Classical

variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  (P : Smooth K R) (Q : Smooth K S) (f : R →ₐ[K] S)

structure Chart : Prop where
  smooth : Q.logarithmic = ∅
  regular : ∀ i, IsLeftRegular (P.weight i)
  localization : Proper.Localized f.toRingHom (factor P)

namespace Chart

variable {P Q f} (h : Chart P Q f)

include h in
theorem unit (i : P.Index) : IsUnit (f (P.weight i)) := by
  have he : P.weight i ∣ factor P := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  exact isUnit_of_dvd_unit (map_dvd f he) h.localization.unit

include h in
theorem invertible (v : List P.Index) : IsUnit (f (denominator P v)) := by
  induction v with
  | nil => change IsUnit (f 1); rw [map_one]; exact isUnit_one
  | cons i v ih => rw [denominator_cons,map_mul]; exact (h.unit i).mul ih

include h in
theorem regular_word (v : List P.Index) : IsLeftRegular (denominator P v) := by
  induction v with
  | nil => exact isUnit_one.isRegular.left
  | cons i v ih => exact (h.regular i).mul ih

include h in
theorem injection : Function.Injective f := by
  intro a b he
  obtain ⟨n,hn⟩ := h.localization.kill (a-b) (by change f (a-b) = 0; rw [map_sub,he,sub_self])
  obtain ⟨v,hv⟩ := factor_word P n
  rw [← hv] at hn
  exact sub_eq_zero.mp (h.regular_word v (hn.trans (mul_zero _).symm))

include h in
theorem preserves : P.Preserves Q f := by
  intro i hi
  have hu : IsUnit (f (P.x i)) := by simpa only [Smooth.weight,ite_eq_left hi] using h.unit i
  exact ⟨hu.isRegular.left,Submonoid.subset_closure (Or.inl hu)⟩

variable {H : Type} [Fintype H] (D : Calculus K H)

def absolute := (h.preserves.compatible P Q D f).transition

def rel := (h.absolute D).rel

theorem reversible : Proper.Reversible (h.rel D) :=
  Proper.reversible _ (Proper.ordinary P Q f h.smooth) h.localization

theorem faithful : Function.Injective (h.rel D).pull := injective _ (h.reversible D) h.injection

theorem closed (hd : Commuting D) : (h.rel D).Closed P.vertical Q.vertical :=
  (h.preserves.compatible P Q D f).adapted.closed ((h.preserves.compatible P Q D f).closed hd)

theorem clear [CharZero K] {w : Form Q.Index S} (hw : Skew w) :
    ∃ (v : List P.Index) (z : Form P.Index R), Skew z ∧ (h.rel D).pull z = f (denominator P v) • w := by
  obtain ⟨n,z,hz,he⟩ := lift _ (h.reversible D) h.injection (factor P) h.localization.lift (unit_two K S) hw
  obtain ⟨v,hv⟩ := factor_word P n
  refine ⟨v,z,hz,?_⟩
  rw [hv,map_pow]; exact he

end Chart

end Chart

end
end SharpPeriods.LogComparison
