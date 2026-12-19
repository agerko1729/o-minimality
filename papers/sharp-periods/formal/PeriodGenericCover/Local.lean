module

public import PeriodGenericCover.Diagram
public import PeriodGenericCover.Principal

@[expose] public section

/-!
# Affine descent for retained subcovers of the pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.GenericCover

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Reducible AlgebraicPairs Cech FormalComparison.Pair AffineDescent

open scoped Classical

variable {X : Scheme.{0}} {K : Type} [Field K] {l m : ℕ} {f : X ⟶ Spec (.of K)}
  {V : Member X} {U : Opens X m} {W : Opens X l} {A : Covering m K} {B : Covering l K}
  (D : Realizes f V U A) (E : Realizes f V W B)

include D in
theorem add_near (j : Index m) (v : Fin m) (x : A.ring j) (hx : Inside (D.chart j).into (U v) x) :
    Near (A.restrict _ _ (add_le v.succ j)) x (A.ideal j) (A.ideal (addVertex v.succ j)) := by
  rw [D.zero,D.zero]
  apply near x _ (D.chart j) (D.chart _) (D.maps _) (add_role v j).le
  rw [add_on]
  rintro _ ⟨w,rfl⟩
  exact ⟨hx (mem_range_self w),(D.chart j).inside (mem_range_self (principal x w))⟩

variable (a : Fin l → Fin m) (hc : Covers V (U ∘ a))

include D hc in
theorem trivializations (i : Index m) : Nonempty (Trivializations i A (Leray.kept a)) := by
  obtain ⟨P⟩ := basis (D.chart i).into (U ∘ a) (D.covers i _ hc)
  let v t := a (P.chart t)
  have hv (t) : (v t).succ ∈ Leray.kept a := Finset.mem_image_of_mem _ (Finset.mem_univ (P.chart t))
  refine ⟨⟨P.count,P.p,top_unique (P.cover.ge.trans le_sup_left),fun t => ⟨(v t).succ,hv t⟩,?_⟩⟩
  intro t j e
  have hx := pull_inside _ _ _ (A.restrict i j e) (P.inside t)
  rw [D.maps e] at hx
  exact add_near D j (v t) _ hx

include D hc in
theorem local_cover : AffineDescent.LocalCover A a := fun i _ _ => trivializations D a hc i

end SharpPeriods.GenericCover
