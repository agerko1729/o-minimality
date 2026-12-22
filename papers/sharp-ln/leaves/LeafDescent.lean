import LeafProduct
import SharpPfaffian.Geometry.Estimate

/-!
# Counting transverse hits on a prefix

Quantify the one-leaf induction in Speissegger, The Pfaffian closure
of an o-minimal structure, Theorem 2.6. Remove one constraint at a
lexicographic extremum. The coordinate rank
labels give a parametrization of the entire transverse component.
Rolle can thus be used on a single regular arc, even if its two ends
project to the same point. The descent and its exponent follow
`SharpPfaffian.Geometry.Descent` and `Estimate`.
-/

set_option autoImplicit false

noncomputable section

namespace SharpLN.Rolle

open LN Filtration Presentation Extension Set Filter Function Module
open scoped Topology

open Triangular (CurveSheets transverse_sheets projection projection_continuous)
open ExpCrossing

variable {m j : ℕ} {W S : Set (RealSpace m)} {P : System W}

private theorem unique_hit {t : RealSpace m → Submodule ℝ (RealSpace m)} {i : Fin m}
    (h : CurveSheets S t i) (c : Condition W) (hW : S ⊆ W)
    (hn : ∀ x ∈ S, ∀ v ∈ t x, c.row x v = 0 → v = 0)
    {x y : S} (hy : y ∈ connectedComponent x)
    (ha : x.val ∈ c.locus) (hb : y.val ∈ c.locus) : x = y := by
  obtain ⟨u,hu⟩ := h.parametrization x
  let I := projection S i '' connectedComponent x
  have hI : I.OrdConnected :=
    (isPreconnected_connectedComponent.image _ projection_continuous.continuousOn).ordConnected
  have hs (s : ℝ) (hs : s ∈ I) :
      u s ∈ S ∧ ContDiffAt ℝ 1 u s ∧ deriv u s ∈ t (u s) ∧ deriv u s i = 1 := by
    obtain ⟨z,hz,rfl⟩ := hs
    change u (z.val i) ∈ S ∧ _
    obtain ⟨he,hd,ht,hv⟩ := hu z hz
    exact ⟨he.symm ▸ z.prop,hd,he.symm ▸ ht,hv⟩
  have never {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
      (ha' : u a ∈ c.locus) (hb' : u b ∈ c.locus) : ¬ a < b := by
    intro hab
    have hsub := hI.out ha hb
    obtain ⟨s,hs',hz⟩ := c.rolle a b u hab (fun s ht =>
      ⟨hW (hs s (hsub ht)).1,(hs s (hsub ht)).2.1⟩) ha' hb'
    obtain ⟨hp,_,ht,he⟩ := hs s (hsub hs')
    rw [hn _ hp _ ht hz] at he
    exact zero_ne_one he
  have hxI : x.val i ∈ I := ⟨x,mem_connectedComponent,rfl⟩
  have hyI : y.val i ∈ I := ⟨y,hy,rfl⟩
  have hx' : u (x.val i) ∈ c.locus := (hu x mem_connectedComponent).1.symm ▸ ha
  have hy' : u (y.val i) ∈ c.locus := (hu y hy).1.symm ▸ hb
  exact h.inj x mem_connectedComponent hy (le_antisymm
    (le_of_not_gt (never hyI hxI hy' hx')) (le_of_not_gt (never hxI hyI hx' hy')))

namespace Stratum

variable (T : Stratum P)

def hits (j : ℕ) := {x ∈ T.carrier j | P.plane T.plane j x = ⊥}

theorem extremum (hj : j ≤ m) {S : Set (RealSpace m)} (hsub : T.carrier j ⊆ S)
    {p x : RealSpace m} (hx : x ∈ T.carrier j) (hc : x ∈ connectedComponentIn S p)
    (hm : ∀ y ∈ connectedComponentIn S p, ¬ Improves x y) : x ∈ T.hits j := by
  refine ⟨hx,bot_unique fun v hv => ?_⟩
  change v = 0
  by_contra hn
  obtain ⟨k,⟨c⟩⟩ := T.sheets hj hx
  let e : Fin 0 ↪ Fin m := Fin.castLEEmb (Nat.zero_le m)
  have he : linearProject e v = 0 := Subsingleton.elim _ _
  obtain ⟨C,_,hC,hs,ht,y,hy,_,hi⟩ := c.lex (linearProject e)
    (fun y hy => (CoordinateRanks.image (T.labels j hj _ hy.1 _ hx.1) e).le)
    (fun i h y hy => CoordinateRanks.vanish (T.labels j hj _ hx.1 _ hy.1) e i h)
    ⟨v,hv,he,hn⟩ univ_mem
  have hCS : C ⊆ connectedComponentIn S p := by
    rw [connectedComponentIn_eq hc]
    exact ht.isPreconnected.subset_connectedComponentIn hC (hs.trans (inter_subset_left.trans hsub))
  exact hm y (hCS hy) hi

theorem hits_count (a : Fin m) :
    (T.hits (a.val+1)).encard ≤ ENat.card (ConnectedComponents (T.carrier a.val)) := by
  classical
  let j := a.val
  let S := T.carrier j
  let t := P.plane T.plane j
  let Z := T.hits (j+1)
  change Z.encard ≤ ENat.card (ConnectedComponents S)
  rcases Z.eq_empty_or_nonempty with he | ⟨z,hz⟩
  · simp [he]
  have hl (x) (hx : x ∈ T.source) : P.plane T.plane (j+1) x = ⊥ := by
    have he := CoordinateRanks.dimension (T.labels (j+1) a.isLt x hx z hz.1.1)
    rw [hz.2,finrank_bot] at he
    exact Submodule.finrank_eq_zero.mp he
  have hn (x) (hx : x ∈ S) (v) (hv : v ∈ t x) (hv' : P.row a x v = 0) : v = 0 := by
    have hh : v ∈ P.plane T.plane (a.val+1) x := by
      rw [P.plane_succ]; exact ⟨hv,hv'⟩
    rw [hl x hx.1] at hh
    exact hh
  have hT := transverse_sheets (S := S) (t := t) (fun _ hx => T.sheets (Nat.le_of_lt a.isLt) hx)
    (fun x hx y hy => T.labels j a.isLt.le x hx.1 y hy.1) hn
  have hs (x : Z) : x.val ∈ S ∧ x.val ∈ (P.test a).locus := by
    obtain ⟨hx,hx'⟩ := x.prop.1
    rw [P.locus_succ] at hx'
    exact ⟨⟨hx,hx'.1⟩,hx'.2⟩
  let inc (x : Z) : S := ⟨x.val,(hs x).1⟩
  have hi : Injective (ConnectedComponents.mk ∘ inc) := by
    intro x y he
    have hc : inc y ∈ connectedComponent (inc x) := ConnectedComponents.coe_eq_coe'.mp he.symm
    suffices hh : inc x = inc y from Subtype.ext (congrArg (fun z : S => z.val) hh)
    rcases hT with ht | ⟨i,ht⟩
    · let _ := ht
      rw [connectedComponent_eq_singleton,mem_singleton_iff] at hc
      exact hc.symm
    · exact unique_hit ht (P.test a) (inter_subset_left.trans T.subset) hn hc (hs x).2 (hs y).2
  exact ENat.card_le_card_of_injective hi

end Stratum

theorem prefix_step (P : System W) (a : Fin m) {A : Set (RealSpace m)} (hA : IsCompact A)
    (s : Finset (Stratum P)) (hcov : A = ⋃ T ∈ s, T.source) :
    ENat.card (ConnectedComponents ↥(A ∩ P.locus (a.val+1))) ≤
      ∑ T ∈ s, ENat.card (ConnectedComponents (T.carrier a.val)) := by
  let j := a.val+1
  let S := A ∩ P.locus j
  have hW : A ⊆ W := hcov ▸ iUnion₂_subset fun T _ => T.subset
  have hk : IsCompact S := P.compact j hA hW
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hk
  calc
    _ ≤ (⋃ T ∈ s, T.hits j).encard := ExpCrossing.component_bound_of_hits (by
      intro p hp
      have hK : IsCompact (connectedComponentIn S p) := by
        rw [connectedComponentIn_eq_image hp]
        exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
      obtain ⟨z,hz,hm⟩ := lex_extremum hK ⟨p,mem_connectedComponentIn hp⟩
      have hs := connectedComponentIn_subset _ _ hz
      obtain ⟨T,hT,ht⟩ := mem_iUnion₂.mp (hcov ▸ hs.1)
      have hsub : T.source ⊆ A := hcov.symm ▸ subset_iUnion₂_of_subset T hT subset_rfl
      exact ⟨z,hz,mem_iUnion₂_of_mem hT (T.extremum a.isLt
        (inter_subset_inter_left _ hsub) ⟨ht,hs.2⟩ hz hm)⟩)
    _ ≤ ∑ T ∈ s, (T.hits j).encard := Finset.set_encard_biUnion_le s _
    _ ≤ _ := Finset.sum_le_sum fun T _ => T.hits_count a

/-- Base inputs for the induction. Only the base test has a
component estimate. The cover and its exhaustions do not involve
the solutions of any of the equations. -/
structure Descent (P : System W) (cost : ℕ → ℕ → Set (RealSpace m) → Prop)
    (u q e : ℕ → ℕ) : Prop where
  base : ∀ F D A, cost F D A → IsCompact A → A ⊆ W → b₀ A ≤ ((D+2)^e F : ℕ)
  cover : ∀ F D A, cost F D A → IsCompact A → A ⊆ W →
    ∃ s : Finset (Rolle.Stratum P), s.card ≤ (D+2)^q F ∧ A = (⋃ T ∈ s, T.source) ∧
      ∀ T ∈ s, ∀ B : Finset (RealSpace m), (B : Set (RealSpace m)) ⊆ T.source →
        ∃ d U, d+2 ≤ (D+2)^q F ∧ cost (u F) d U ∧ IsCompact U ∧
          (B : Set (RealSpace m)) ⊆ U ∧ U ⊆ T.source

namespace Descent

variable {P : System W} {cost : ℕ → ℕ → Set (RealSpace m) → Prop} {u q e : ℕ → ℕ}

private theorem reserve {j Q E q : ℕ} (hq : q ≤ Q) :
    q * (1 + (2*(Q+1))^j*(E+1)) ≤ (2*(Q+1))^(j+1)*(E+1) := by
  have hp : 0 < (2*(Q+1))^j*(E+1) := by positivity
  calc
    _ ≤ (Q+1) * (2*((2*(Q+1))^j*(E+1))) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by rw [pow_succ]; ring

theorem boundWithin (h : Descent P cost u q e) {j F D Q E : ℕ} (hj : j ≤ m)
    (hq : ∀ i ≤ j, q ((u^[i]) F) ≤ Q) (he : e ((u^[j]) F) ≤ E)
    {A : Set (RealSpace m)} (hA : cost F D A) (hk : IsCompact A) (hs : A ⊆ W) :
    b₀ (A ∩ P.locus j) ≤ ((D+2)^((2*(Q+1))^j*(E+1)) : ℕ) := by
  induction j generalizing F D A with
  | zero =>
    rw [P.locus_zero,inter_univ,pow_zero,one_mul]
    apply (h.base _ _ _ hA hk hs).trans
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) (he.trans (Nat.le_succ _)))
  | succ j ih =>
    let a : Fin m := ⟨j,by omega⟩
    obtain ⟨s,hn,hcov,hex⟩ := h.cover _ _ _ hA hk hs
    let Z := ((D+2)^q F)^((2*(Q+1))^j*(E+1))
    have hb (T : Rolle.Stratum P) (hT : T ∈ s) : b₀ (T.carrier j) ≤ Z := by
      apply component_exhaustion
      intro B hB
      obtain ⟨d,U,hd,hU,hu,hsU,hUT⟩ := hex T hT B (hB.trans inter_subset_left)
      refine ⟨U ∩ P.locus j, subset_inter hsU (hB.trans inter_subset_right),
        inter_subset_inter_left _ hUT, ?_⟩
      have hq' (i : ℕ) (hi : i ≤ j) : q ((u^[i]) (u F)) ≤ Q := hq (i+1) (by omega)
      exact (ih (by omega) hq' he hU hu (hUT.trans T.subset)).trans
        (Nat.cast_le.mpr (Nat.pow_le_pow_left hd _))
    have hnum : s.card * Z ≤ (D+2)^((2*(Q+1))^(j+1)*(E+1)) := calc
      _ ≤ (D+2)^q F * Z := Nat.mul_le_mul_right Z hn
      _ = (D+2)^(q F * (1+(2*(Q+1))^j*(E+1))) := by
        rw [mul_add,mul_one,pow_add,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (reserve (hq 0 (by omega)))
    calc
      _ ≤ ∑ T ∈ s, b₀ (T.carrier j) := prefix_step P a hk s hcov
      _ ≤ ∑ _T ∈ s, (Z : ℕ∞) := Finset.sum_le_sum hb
      _ = ((s.card * Z : ℕ) : ℕ∞) := by simp
      _ ≤ _ := Nat.cast_le.mpr hnum

/-- The same bound applies to every prefix. The only format
at which the monotone base estimate is needed is `(u^[F]) F`. -/
theorem bound (h : Descent P cost u q e)
    (hu : ∀ F, F ≤ u F) (hq : Monotone q) (he : Monotone e)
    {j F D : ℕ} (hj : j ≤ m) (hf : j ≤ F)
    {A : Set (RealSpace m)} (hA : cost F D A) (hk : IsCompact A) (hs : A ⊆ W) :
    b₀ (A ∩ P.locus j) ≤ ((D+2)^exponent u q e F F : ℕ) := by
  have hm : Monotone (fun i => (u^[i]) F) := monotone_nat_of_le_succ fun i => by
    rw [Function.iterate_succ_apply']
    exact hu _
  let H := (u^[F]) F
  have hh := h.boundWithin hj (fun i hi => hq (hm (hi.trans hf))) (he (hm hf)) hA hk hs
  refine hh.trans (Nat.cast_le.mpr (Nat.pow_le_pow_right (by omega) ?_))
  exact Nat.mul_le_mul_right (e H+1) (Nat.pow_le_pow_right (by omega) hf)

end Descent

end SharpLN.Rolle
