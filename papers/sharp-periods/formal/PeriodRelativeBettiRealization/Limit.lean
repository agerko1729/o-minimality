module

public import PeriodRelativeBettiPerverse.Strata

@[expose] public section

/-!
# A uniform degree bound without compactness of the base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical Schemes RelativeBetti.Geometric

variable {X Y S : Space} (p : X ⟶ S) (i : Y ⟶ X)
  [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]

open RelativeBetti

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left] in
theorem blank (s : Point S) (h : s ∉ range (along p)) (k : ℕ) : Subsingleton (betti p i s k) := by
  have hg (x : Point (fiber p s)) : False := by
    obtain ⟨y,hy⟩ := (fiberHomeo p s) x
    exact h ⟨y,hy⟩
  let A := range (along (fiberMap p s i))
  have : Subsingleton (Cycles.Chains.Chain (Point (fiber p s)) k) :=
    ⟨fun _ _ => Finsupp.ext fun σ => (hg (σ (.single 0))).elim⟩
  have := (Cycles.Chains.residue_surjective A k).subsingleton
  exact (Cycles.Chains.image_injective A k).subsingleton

/-- The image of the quasi-compact total space lies in finitely
many affine opens of the base. Fibers elsewhere are empty. -/
theorem bounded : ∃ n, Perverse.BoundedBy p i n := by
  let A := fun x : S.left => Chart.above x
  have he : range p.left ⊆ ⋃ x, (A x).support := fun x _ => mem_iUnion.mpr ⟨x,Chart.above_mem _⟩
  obtain ⟨L,hL⟩ := (isCompact_range p.left.continuous).elim_finite_subcover
    (fun x => (A x).support) (fun x => (A x).support_open) he
  have hj (j : L) : ∃ n, ∀ k ≥ n, ∀ t : Point (affine (A j.val).ring),
      Subsingleton (betti p i (along (A j.val).enter t) k) := by
    let u := (A j.val).enter
    let _ : LocallyOfFiniteType (affine (A j.val).ring).hom :=
      u.w ▸ inferInstanceAs (LocallyOfFiniteType (u.left ≫ S.hom))
    obtain ⟨n,hn⟩ := Degrees.bound (pr₂ p u) (pullMap p u i)
    refine ⟨n,fun k hk t => ?_⟩
    let _ := hn t k hk
    exact (rebase p i k u t).surjective.subsingleton
  obtain ⟨n,hn⟩ := Degrees.finite_bound _ hj
  refine ⟨n,fun s k hk => ?_⟩
  by_cases h : s ∈ range (along p)
  · have e : origin s ∈ range p.left := by
      obtain ⟨t,rfl⟩ := h
      exact ⟨origin t,rfl⟩
    obtain ⟨j,hj',hs⟩ := mem_iUnion₂.mp (hL e)
    obtain ⟨z,hz⟩ := (A j).image.superset hs
    rw [← hz]
    exact hn ⟨j,hj'⟩ k hk (specMap z)
  exact blank p i s h k

end SharpPeriods.PerversePeriods
