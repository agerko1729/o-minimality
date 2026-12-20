module

public import PeriodRelativeBettiNerve.Fiber
public import PeriodRelativeBettiNerve.Slide

@[expose] public section

/-!
# Closed maps with semialgebraic fibers satisfy the local comparison criterion
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set CategoryTheory Cycles.Chains

variable {X : TopCat.{0}} {A U W : Set X} (H : Deformation A U W)

include H in
theorem deform_fill {k : ℤ} {z : Chains X} (hk : z ∈ degree X k) (hu : z ∈ inside U)
    (ha : differential X z ∈ inside A) :
    ∃ b ∈ degree X (k+1), b ∈ inside W ∧ z - differential X b ∈ inside A := by
  have he (n) : ∃ b ∈ supports (within W (n+1)), z n - boundary X n b ∈ supports (within A n) ∧
      (k ≠ n → b = 0) := by
    by_cases e : k = n
    · have h : IsCycle A n (z n) := by
        cases n with
        | zero => trivial
        | succ n => exact ha n
      obtain ⟨b,hb,hd⟩ := H.fill (hu n) h
      exact ⟨b,hb,hd,fun hh => (hh e).elim⟩
    exact ⟨0,Submodule.zero_mem _,by simp [hk n e],fun _ => rfl⟩
  choose a hw ha he using he
  let b : Chains X := fun n => match n with
    | 0 => 0
    | j+1 => a j
  refine ⟨b,?_,?_,ha⟩
  · intro j hj
    cases j with
    | zero => rfl
    | succ j => exact he j (by omega)
  intro j
  cases j with
  | zero => exact Submodule.zero_mem _
  | succ j => exact hw j

namespace Over

variable {D : Object} {Y : TopCat.{0}} (p : Over D Y) (x : Y)

theorem proper (hc : ∀ i, IsClosedMap (p.p i)) (hd : ∀ i, Deforms (p.p i ⁻¹' {x})) :
    p.localRetracts x := by
  intro i W ho hx
  obtain ⟨V,hv,hu,⟨H⟩⟩ := (hd i).shrink (ho.preimage (p.p i).continuous) (preimage_mono (singleton_subset_iff.mpr hx))
  let U := W ∩ (p.p i '' Vᶜ)ᶜ
  have he : p.p i ⁻¹' U ⊆ V := fun _ hz => by_contra fun hn => hz.2 ⟨_,hn,rfl⟩
  refine ⟨U,ho.inter (hc i _ hv.isClosed_compl).isOpen_compl,⟨hx,?_⟩,inter_subset_left,?_⟩
  · rintro ⟨z,hz,rfl⟩
    exact hz (hu rfl)
  exact fun _ _ hk ha hb => deform_fill H hk (fun n _ h y => he (ha n h y)) hb

/-- A proper diagram with neighborhood deformations around its
fibers is exact as soon as all its fiber diagrams are exact. -/
theorem closed (hc : ∀ i, IsClosedMap (p.p i)) (hd : ∀ x i, Deforms (p.p i ⁻¹' {x}))
    (he : ∀ x, (p.res {x}).Exact) : D.Exact :=
  p.fibers (fun x => p.proper x hc (hd x)) he

end Over

end SharpPeriods.Hyperdescent
