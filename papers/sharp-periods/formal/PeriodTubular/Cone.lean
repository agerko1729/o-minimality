module

public import PeriodAlgebraicBundleCurve.Excision

@[expose] public section

/-!
# Local primitives exist for every relative cocycle
-/

namespace SharpPeriods.Tubular

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## The relative cone over a punctured normal disc
-/

section tAlgebra

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
  {A B C D : AlgebraicBundleLine.Complex K 0} (p : Map A B) (f : Map B C) (g : Map C D)
  (r : D.H →ₗ[K] E)

structure Disk : Prop where
  equal : ∀ v, g.f (f.f v) = 0
  mayer : Bijective (g.include' f equal).h
  one : Injective (f.h.comp p.h)
  exact : g.h.ker ≤ (f.h.comp p.h).range
  kernel : g.h.range = r.ker
  onto : Surjective r

namespace Disk
variable {p f g r} (h : Disk p f g r)

def puncture : B.H ≃ₗ[K] g.cone.H := LinearEquiv.ofBijective _ h.mayer

theorem project (x) : g.project (h.puncture x) = f.h x := by
  obtain ⟨v,rfl⟩ := B.onto x
  rfl

def wind : D.H →ₗ[K] B.H := h.puncture.symm.toLinearMap.comp g.insert

theorem lift (x) : h.puncture (h.wind x) = g.insert x := h.puncture.apply_symm_apply _

theorem regular (x) : f.h (h.wind x) = 0 := by
  rw [← h.project,h.lift]
  exact g.ker_project.ge ⟨x,rfl⟩

def boundary : D.H →ₗ[K] p.cone.H := -p.insert.comp h.wind

theorem boundary_kernel : h.boundary.ker = r.ker := by
  rw [← h.kernel,← g.ker_insert]
  apply le_antisymm
  · intro x hx
    have hz : h.wind x ∈ p.insert.ker := neg_eq_zero.mp hx
    obtain ⟨y,hy⟩ := p.ker_insert.le hz
    have hy' : y = 0 := h.one (by rw [LinearMap.comp_apply,hy,h.regular,map_zero])
    change g.insert x = 0
    rw [← h.lift,← hy,hy',map_zero,map_zero]
  · intro x hx
    change -p.insert (h.puncture.symm (g.insert x)) = 0
    rw [LinearMap.mem_ker.mp hx,map_zero,map_zero,neg_zero]

theorem boundary_onto : Surjective h.boundary := by
  intro v
  have hp : p.h (p.project v) = 0 := p.range_project.le ⟨_,rfl⟩
  have hz : p.project v = 0 := h.one (by rw [LinearMap.comp_apply,hp,map_zero,map_zero])
  obtain ⟨z,hz⟩ := p.ker_project.le hz
  have hf : f.h z ∈ g.h.ker := by rw [← h.project]; exact g.range_project.le ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := h.exact hf
  change f.h (p.h x) = f.h z at hx
  have he : h.puncture (p.h x-z) ∈ g.project.ker := by
    rw [LinearMap.mem_ker,h.project,map_sub,hx,sub_self]
  obtain ⟨y,hy⟩ := g.ker_project.le he
  have hw : h.wind y = p.h x-z := h.puncture.injective (by rw [h.lift,hy])
  refine ⟨y,?_⟩
  change -p.insert (h.wind y) = v
  rw [hw,map_sub,show p.insert (p.h x) = 0 from p.ker_insert.ge ⟨x,rfl⟩,zero_sub,neg_neg,hz]
end Disk

end tAlgebra

/-!
## Normalization by the jump of local primitives
-/

section tCalc

namespace Disk
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
  {A B C D : AlgebraicBundleLine.Complex K 0} {p : Map A B} {f : Map B C} {g : Map C D}
  {r : D.H →ₗ[K] E} (h : Disk p f g r)

def descend := (r.ker.liftQ h.boundary h.boundary_kernel.ge).comp
  (r.quotKerEquivOfSurjective h.onto).symm.toLinearMap

theorem descends (x : D.H) : h.descend (r x) = h.boundary x := by
  change (r.ker.liftQ h.boundary h.boundary_kernel.ge) ((r.quotKerEquivOfSurjective h.onto).symm (r x)) = _
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply,Submodule.liftQ_apply]

theorem bijective : Bijective h.descend := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro x hx
    obtain ⟨z,rfl⟩ := h.onto x
    rw [LinearMap.mem_ker,h.descends] at hx
    exact h.boundary_kernel.le hx
  · intro y
    obtain ⟨x,rfl⟩ := h.boundary_onto y
    exact ⟨r x,h.descends x⟩

def iso := LinearEquiv.ofBijective h.descend h.bijective

variable (z : p.cone.Z) (c : A.E) (u : C.E)
  (hc : A.d c = z.val.1) (hu : C.d u = f.f (z.val.2 - p.f c))

include h hu in
theorem closed : g.f u ∈ D.Z := by
  change D.d (g.f u) = 0
  rw [g.chain,hu,h.equal]

include h hc hu in
theorem computes : h.iso (r (D.cls ⟨g.f u,h.closed z c u hu⟩)) = p.cone.cls z := by
  let x := p.f c - z.val.2
  have hx : x ∈ B.Z := by
    change B.d (p.f c - z.val.2) = 0
    rw [map_sub,p.chain,hc,p.balance,sub_self]
  let w : B.Z := ⟨x,hx⟩
  let v : D.Z := ⟨_,h.closed z c u hu⟩
  have he : h.wind (D.cls v) = B.cls w := by
    apply h.puncture.injective
    rw [h.lift,g.insert_eq]
    change _ = (g.include' f h.equal).h (B.cls w)
    rw [Map.cls,g.cone.equality]
    refine ⟨(u,0),?_⟩
    change (C.d u,g.f u-D.d 0) = (0-f.f (p.f c-z.val.2),g.f u-0)
    rw [hu,map_zero,zero_sub,← map_neg,neg_sub]
  change h.descend (r (D.cls v)) = _
  rw [h.descends]
  change -p.insert (h.wind (D.cls v)) = p.cone.cls z
  rw [he,p.insert_eq,neg_eq_iff_add_eq_zero,← map_add,p.cone.exact]
  refine ⟨(c,0),?_⟩
  change (A.d c,p.f c-B.d 0) = (0+z.val.1,x+z.val.2)
  simp only [hc,map_zero,zero_add,sub_zero,x,sub_add_cancel]

end Disk

end tCalc

/-!
## Local primitives exist for every relative cocycle
-/

section tExists

namespace Disk
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
  {A B C D : AlgebraicBundleLine.Complex K 0} {p : Map A B} {f : Map B C} {g : Map C D}
  {r : D.H →ₗ[K] E} (h : Disk p f g r)

include h in
theorem primitives (z : p.cone.Z) : ∃ c u, A.d c = z.val.1 ∧ C.d u = f.f (z.val.2-p.f c) := by
  have hp : p.h (p.project (p.cone.cls z)) = 0 := p.range_project.le ⟨_,rfl⟩
  have hz : p.project (p.cone.cls z) = 0 := h.one (by rw [LinearMap.comp_apply,hp,map_zero,map_zero])
  obtain ⟨c,hc⟩ := (A.exact (p.proj.z z)).mp hz
  change A.d c = z.val.1 at hc
  have hx : z.val.2-p.f c ∈ B.Z := by
    change B.d (z.val.2-p.f c) = 0
    rw [map_sub,p.chain,hc,p.balance,sub_self]
  let x : B.Z := ⟨_,hx⟩
  have hf : f.h (B.cls x) ∈ g.h.ker := by rw [← h.project]; exact g.range_project.le ⟨_,rfl⟩
  obtain ⟨y,hy⟩ := h.exact hf
  obtain ⟨v,rfl⟩ := A.onto y
  obtain ⟨u,hu⟩ := (C.equality (f.z x) (f.z (p.z v))).mp hy.symm
  refine ⟨c+v.val,u,by rw [map_add,show A.d v.val = 0 from v.prop,hc,add_zero],?_⟩
  change C.d u = f.f (z.val.2-p.f c) - f.f (p.f v.val) at hu
  rw [map_add,sub_add_eq_sub_sub,map_sub,hu]

end Disk

end tExists

end
end SharpPeriods.Tubular
