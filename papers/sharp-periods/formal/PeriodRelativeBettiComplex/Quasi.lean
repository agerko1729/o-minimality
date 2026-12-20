module

public import PeriodRelativeBettiComplex.Grading

@[expose] public section

/-!
# Computing homology equivalences by lifting chains and boundaries
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Map

variable {C D E : Complex} (f : Map C D) (g : Map D E) {k : ℤ}

@[simp] theorem zero : f 0 = 0 := f.toLinear.map_zero
@[simp] theorem add (x y : C.V) : f (x+y) = f x + f y := f.toLinear.map_add _ _
@[simp] theorem sub (x y : C.V) : f (x-y) = f x - f y := f.toLinear.map_sub _ _
@[simp] theorem smul (a : ℂ) (x : C.V) : f (a • x) = a • f x := f.toLinear.map_smul _ _

variable {f g}

theorem Quasi.across (h : f.Quasi) : C.Acyclic ↔ D.Acyclic := by
  constructor
  · intro he k y hy
    obtain ⟨x,hx,ha⟩ := (h k).surj hy
    exact sub_add_cancel y (f x) ▸ (D.bounds k).add_mem ha (f.bound (he _ hx))
  intro he k x hx
  exact (h k).inj hx (he k (f.cycle hx))

theorem QuasiAt.comp (hg : g.QuasiAt k) (hf : f.QuasiAt k) : (g.comp f).QuasiAt k where
  inj hx hy := hf.inj hx (hg.inj (f.cycle hx) hy)
  surj {z} hz := by
    obtain ⟨y,hy,ha⟩ := hg.surj hz
    obtain ⟨x,hx,hb⟩ := hf.surj hy
    refine ⟨x,hx,?_⟩
    simpa only [comp_apply,sub,sub_add_sub_cancel] using (E.bounds k).add_mem ha (g.bound hb)

theorem QuasiAt.left (h : (g.comp f).QuasiAt k) (hg : g.QuasiAt k) : f.QuasiAt k where
  inj hx hy := h.inj hx (g.bound hy)
  surj {y} hy := by
    obtain ⟨x,hx,ha⟩ := h.surj (g.cycle hy)
    exact ⟨x,hx,hg.inj ((D.cycles k).sub_mem hy (f.cycle hx)) ((g.sub _ _).symm ▸ ha)⟩

theorem QuasiAt.right (h : (g.comp f).QuasiAt k) (hf : f.QuasiAt k) : g.QuasiAt k where
  inj {y} hy hb := by
    obtain ⟨x,hx,ha⟩ := hf.surj hy
    have ht := (E.bounds k).sub_mem hb (g.bound ha)
    rw [sub,sub_sub_cancel] at ht
    exact sub_add_cancel y (f x) ▸ (D.bounds k).add_mem ha (f.bound (h.inj hx ht))
  surj hz := by
    obtain ⟨x,hx,ha⟩ := h.surj hz
    exact ⟨f x,f.cycle hx,ha⟩

theorem Quasi.comp (hg : g.Quasi) (hf : f.Quasi) : (g.comp f).Quasi := fun k => (hg k).comp (hf k)
theorem Quasi.left (h : (g.comp f).Quasi) (hg : g.Quasi) : f.Quasi := fun k => (h k).left (hg k)
theorem Quasi.right (h : (g.comp f).Quasi) (hf : f.Quasi) : g.Quasi := fun k => (h k).right (hf k)

theorem quasi {r : Map D C} (hl : ∀ k x, x ∈ C.cycles k → x - r (f x) ∈ C.bounds k)
    (hr : ∀ k y, y ∈ D.cycles k → y - f (r y) ∈ D.bounds k) : f.Quasi :=
  fun k => ⟨fun {x} hx he => sub_add_cancel x (r (f x)) ▸ (C.bounds k).add_mem (hl _ _ hx) (r.bound he),
    fun {y} hy => ⟨r y,r.cycle hy,hr _ _ hy⟩⟩

theorem inverse {r : Map D C} (hl : Function.LeftInverse r f) (hr : Function.RightInverse r f) : f.Quasi :=
  quasi (r := r) (fun _ x _ => by rw [hl x,sub_self];exact Submodule.zero_mem _)
    (fun _ y _ => by rw [hr y,sub_self];exact Submodule.zero_mem _)

/-- Solve a pair of boundary equations simultaneously. -/
theorem Quasi.lift (h : f.Quasi) {x : C.V} {y : D.V}
    (hx : x ∈ C.cycles k) (hy : y ∈ D.grade (k+1)) (hd : D.d y = f x) :
    ∃ a ∈ C.grade (k+1), C.d a = x ∧ y - f a ∈ D.bounds (k+1) := by
  obtain ⟨a,ha,he⟩ := (h k).inj hx ⟨y,hy,hd⟩
  have hc : y - f a ∈ D.cycles (k+1) := ⟨(D.grade _).sub_mem hy (f.graded ha),by
    change D.d _ = 0
    rw [map_sub,hd,f.commutes,he,sub_self]⟩
  obtain ⟨b,hb,hb'⟩ := (h _).surj hc
  exact ⟨a+b,(C.grade _).add_mem ha hb.1,by rw [map_add,he,show C.d b = 0 from hb.2,add_zero],
    by rwa [add,sub_add_eq_sub_sub]⟩

end Map

end SharpPeriods.Hyperdescent
