module

public import PeriodSpecializationPush.Axis

@[expose] public section

/-!
# Projection of the product of the two extremal coefficients
-/

namespace SharpPeriods.SpecializationPush

open Function AlgebraicBundleGrowth SpecializationCenter

set_option autoImplicit false

noncomputable section

/-!
## Extraction at the greatest power of the positive axis
-/

section pHigh

open SpecializationOperators SpecializationTails

namespace Axis
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
  {D : Module.End K M} (A : Axis P D) {J : Model P} {v : M} {p : ℕ} (hp : 0 < p)
  (he : ∀ k, primeFree ((A.pair J.R).V (A.layer J v) k) (⨆ j, (A.pair J.R).V (A.layer J v) j) p)
  {e : Fin (n+1) → Symbol n} (r : Relation P e A.x)

theorem desig (j : ℕ) {R : Subring K} {S : Submodule R M} {u : M} (hu : A.sign^j • u ∈ S) : u ∈ S := by
  have h := S.toAddSubgroup.zsmul_mem hu (A.sign^j)
  rwa [← mul_smul,← mul_pow,A.square,one_pow,one_smul] at h

include hp he in
theorem high (hc : ∀ c ∈ r.coefficients, c ∈ J.R) (hr : r.holds v J p) :
    let i := r.I.max' r.ne
    (r.a i).op P.tail.action p v ∈ modp ((A.pair J.R).low (A.layer J v) (↑(p*i))) (A.layer J v) p := by
  let W := A.pair J.R
  let B := A.layer J v
  let i := r.I.max' r.ne
  let a := fun j => A.sign^(p*j) • (r.a j).op P.tail.action p v
  let s := fun j : ℕ => ((p*j:ℕ):ℤ)
  have hs (j : ℕ) (hj : j ∈ r.I) (hij : j ≠ i) : s j < s i :=
    Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (Finset.le_max' _ _ hj) hij) hp)
  have hv (j : ℕ) (hj : j ∈ r.I) : a j ∈ B :=
    B.toAddSubgroup.zsmul_mem (Expr.maps B (A.preserved J v) _ (r.defined hc hj) p (A.anchor J v)) _
  obtain ⟨w,hw,hh⟩ := hr
  have hw' : ∑ j ∈ r.I, W.shift (s j) (a j) = p • w := by
    simpa only [W,s,a,A.shift] using hh
  have hx := W.extract B p r.I s a i (Finset.max'_mem _ _) hs hv (he _) ⟨w,A.covers J v hw,hw'⟩
  exact A.desig _ hx

end Axis

end pHigh

/-!
## Extraction at the least power of the negative axis
-/

section pLow

open SpecializationOperators SpecializationTails

namespace Axis
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
  {D : Module.End K M} (A : Axis P D) {J : Model P} {v : M} {p : ℕ} (hp : 0 < p)
  (he : ∀ k, primeFree ((A.pair J.R).V (A.layer J v) k) (⨆ j, (A.pair J.R).V (A.layer J v) j) p)
  {e : Fin (n+1) → Symbol n} (r : Relation P e A.d)

include hp he in
theorem low (hc : ∀ c ∈ r.coefficients, c ∈ J.R) (hr : r.holds v J p) :
    let i := r.I.min' r.ne
    (r.a i).op P.tail.action p v ∈ modp ((A.pair J.R).low (A.layer J v) (-↑(p*i))) (A.layer J v) p := by
  let W := A.pair J.R
  let B := A.layer J v
  let i := r.I.min' r.ne
  let a := fun j => (r.a j).op P.tail.action p v
  let s := fun j : ℕ => -((p*j:ℕ):ℤ)
  have hs (j : ℕ) (hj : j ∈ r.I) (hij : j ≠ i) : s j < s i :=
    neg_lt_neg (Nat.cast_lt.mpr (Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne (Finset.min'_le _ _ hj) hij.symm) hp))
  have hv (j : ℕ) (hj : j ∈ r.I) : a j ∈ B :=
    Expr.maps B (A.preserved J v) _ (r.defined hc hj) p (A.anchor J v)
  obtain ⟨w,hw,hh⟩ := hr
  have hw' : ∑ j ∈ r.I, W.shift (s j) (a j) = p • w := by
    simpa only [W,s,a,A.lower] using hh
  exact W.extract B p r.I s a i (Finset.min'_mem _ _) hs hv (he _) ⟨w,A.covers J v hw,hw'⟩

end Axis

end pLow

/-!
## Commutation of horizontal expressions modulo integral multiples
-/

section pExchange

open SpecializationTails

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {Q : Weyl K n M} {R : Subring K} {B : Submodule R M}

theorem exchange (hb : Stable Q R B) {p : ℕ} (hp : p.Prime)
    {s t : Expr K (Symbol n)} (hs : s.defined R) (ht : t.defined R) (he : s.poly = t.poly)
    {v : M} (hv : v ∈ B) : ∃ w ∈ B, s.op Q.action p v - t.op Q.action p v = p • w := by
  let u : B := ⟨v,hv⟩
  let x := Reduction.lift B (Reduction.operator hb p s hs) u
  let y := Reduction.lift B (Reduction.operator hb p t ht) u
  have eq : Reduction.project B p x = Reduction.project B p y :=
    DFunLike.congr_fun (Reduction.equal hb p hp hs ht he) (Reduction.project B p u)
  exact (Reduction.zero B p (x-y)).mp (by rw [map_sub,eq,sub_self])

theorem stable_modp {S : Submodule R M} (ha : Stable Q R S) (hb : Stable Q R B) (p : ℕ) :
    Stable Q R (modp S B p) :=
  fun i _ h => modp_map ((Q.action i).restrictScalars R) (ha i) (hb i) p h

theorem product {S T : Submodule R M} (hS : Stable Q R S) (hT : Stable Q R T) (hB : Stable Q R B)
    {p : ℕ} (hp : p.Prime) {s t : Expr K (Symbol n)} (hs : s.defined R) (ht : t.defined R)
    {v : M} (hv : v ∈ B) (h₁ : s.op Q.action p v ∈ modp S B p) (h₂ : t.op Q.action p v ∈ modp T B p) :
    (s.mul t).op Q.action p v ∈ modp S B p ∧ (s.mul t).op Q.action p v ∈ modp T B p := by
  refine ⟨?_,Expr.maps _ (stable_modp hT hB p) s hs p h₂⟩
  have hy : (t.mul s).op Q.action p v ∈ modp S B p := Expr.maps _ (stable_modp hS hB p) t ht p h₁
  obtain ⟨w,hw,he⟩ := exchange hB hp ((Expr.defined_mul s t).mpr ⟨hs,ht⟩)
    ((Expr.defined_mul t s).mpr ⟨ht,hs⟩) (mul_comm _ _) hv
  rw [sub_eq_iff_eq_add.mp he]
  exact (modp S B p).add_mem (multiple _ _ hw) hy

end pExchange

/-!
## Projection of the product of the two extremal coefficients
-/

section pBoth

open SpecializationTails

namespace Axis
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
  {D : Module.End K M} (A : Axis P D) {e : Fin (n+1) → Symbol n}
  (r : Relation P e A.x) (s : Relation P e A.d)

def term := (r.q (r.I.max' r.ne)).mul (s.q (s.I.min' s.ne))

theorem nonzero : (A.term r s).poly ≠ 0 := mul_ne_zero
  (r.nz _ (Finset.max'_mem _ _)) (s.nz _ (Finset.min'_mem _ _))

theorem conic : ∃ k, MvPolynomial.IsWeightedHomogeneous (weight ∘ e) (A.term r s).poly k := by
  obtain ⟨a,ha⟩ := r.homogeneous _ (Finset.max'_mem _ r.ne)
  obtain ⟨b,hb⟩ := s.homogeneous _ (Finset.min'_mem _ s.ne)
  exact ⟨a+b,ha.mul hb⟩

theorem divisible (v : M) : ∃ J : Model P, ∀ᶠ p : ℕ in Filter.atTop, p.Prime →
    ∃ w ∈ A.layer J v, ((A.term r s).rename e).op P.tail.action p v - p • w ∈ D.range := by
  obtain ⟨J,_,hc,hd,he⟩ := r.both s v
  refine ⟨J,?_⟩
  let W := A.pair J.R
  let B := A.layer J v
  have hb (i : ℤ) : Stable P.tail J.R (W.low B i) :=
    (SpecializationOperators.stable_iff _ _ _).mp (W.horizontal (W.stable (A.free J.R) (A.layer_stable J v) i))
  filter_upwards [A.strict J v,he] with p h₁ h₂ hp
  obtain ⟨h₁,hh⟩ := h₁ hp
  obtain ⟨hr,hs⟩ := h₂ hp
  let i := r.I.max' r.ne
  let j := s.I.min' s.ne
  have ha := A.high (J := J) (v := v) hp.pos h₁ r hc hr
  have hd' := A.low (J := J) (v := v) hp.pos h₁ s hd hs
  let l : ℤ := ↑(p*i)
  let m : ℤ := -↑(p*j)
  have hq := product (s := r.a i) (t := s.a j) (hb l) (hb m) (A.preserved J v) hp
    (r.defined hc (Finset.max'_mem _ r.ne)) (s.defined hd (Finset.min'_mem _ s.ne))
    (A.anchor J v) ha hd'
  have hu := hh (p*i) (p*j) ((r.a i).mul (s.a j) |>.op P.tail.action p v) hq.1 hq.2
  exact hu

end Axis

end pBoth

end
end SharpPeriods.SpecializationPush
