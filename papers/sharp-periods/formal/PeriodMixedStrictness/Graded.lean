module

public import PeriodMixedStrictness.Pure
public import PeriodMixedStrictness.Conjugation

@[expose] public section

/-!
# Opposition on each fiber from graded polarizability and its Betti real structure
-/

noncomputable section

open Set Function Module
open scoped Classical

namespace SharpPeriods.MixedStrictness

open CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open scoped AlgebraicGeometry Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

open Hodge.Decomposition MixedComparison
variable {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth)
  (t : Graded D.identify B) (x : Schemes.Point S) (i : Fin l)

open RationalHodge
variable (r : RationalData (data t))

def weightOf := 2 * B.shift i + (depth i : ℤ)

theorem grades (p : ℤ) : IsCompl ((t.H x i).pure.tail (index D B i p))
    (((t.H x i).pure.tail (index D B i (weightOf D B i + 1 - p))).comap (t.H x i).conjugate) := by
  apply opposed
  unfold index level weightOf
  omega

variable (p : ℤ)
include r

theorem spans : W D B x i.succ ≤ (F D B x p ⊓ W D B x i.succ) ⊔
    (barF D B x (weightOf D B i + 1 - p) ⊓ W D B x i.succ) ⊔ W D B x i.castSucc := by
  intro a ha
  let v : upper D B x i := ⟨a,ha⟩
  let q := weightOf D B i + 1 - p
  have e : pr D B x i v ∈ (t.H x i).pure.tail (index D B i p) ⊔
      ((t.H x i).pure.tail (index D B i q)).comap (t.H x i).conjugate := by
    rw [(grades D B t x i p).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp e
  obtain ⟨b,hb',rfl⟩ := (level_iff D B t x i p b).mp hb
  obtain ⟨c,hc',rfl⟩ := (bar_iff D B t x i r q c).mp hc
  have h : (v-(b+c)).val ∈ W D B x i.castSucc :=
    (zero_iff _ _ _ _ _).mp (by rw [map_sub,map_add,he,sub_self])
  exact Submodule.mem_sup.mpr ⟨_,Submodule.add_mem_sup ⟨hb',b.property⟩ ⟨hc',c.property⟩,
    _,h,by change b.val + c.val + (a - (b.val+c.val)) = a; abel⟩

theorem disjoint (a : MixedComparison.V P x) (ha : a ∈ F D B x p ⊓ W D B x i.succ)
    (b : MixedComparison.V P x) (hb : b ∈ barF D B x (weightOf D B i + 1 - p) ⊓ W D B x i.succ)
    (h : a + b ∈ W D B x i.castSucc) : a ∈ W D B x i.castSucc := by
  let v : upper D B x i := ⟨a,ha.2⟩
  let w : upper D B x i := ⟨b,hb.2⟩
  have hz : pr D B x i v = -(pr D B x i w) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_add]
    exact (zero_iff D B x i _).mpr h
  apply (zero_iff D B x i v).mp
  refine Submodule.disjoint_def.mp (grades D B t x i p).disjoint _ ((level_iff _ _ _ _ _ _ _).mpr ⟨v,ha.1,rfl⟩) ?_
  rw [hz]
  exact Submodule.neg_mem _ ((bar_iff D B t x i r _ _).mpr ⟨w,hb.1,rfl⟩)

end SharpPeriods.MixedStrictness
