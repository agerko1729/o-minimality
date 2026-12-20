module

public import PeriodSpecializationEuler.Theorem

@[expose] public section

/-!
# The associated graded module for a normal Weyl coordinate
-/

namespace SharpPeriods.SpecializationGraded

open Function AlgebraicBundleGrowth SpecializationEuler SpecializationDixmier

set_option autoImplicit false

noncomputable section

/-!
## Shifted Weyl action on sequences
-/

section rRaw

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} (P : Weyl K n M) (i : Fin n)

/-- Normal differentiation has degree one and multiplication by the
normal coordinate has degree minus one. -/
def degree (s : Symbol n) : ℤ := - grade i s

def step (a : ℤ) (f : Module.End K M) : Module.End K (ℤ → M) where
  toFun s j := f (s (j-a))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' c v := funext fun j => f.map_smul c (v (j-a))

theorem multiply (a b : ℤ) (f g : Module.End K M) : step a f * step b g = step (a+b) (f*g) := by
  ext v j
  change f (g (v (j-a-b))) = f (g (v (j-(a+b))))
  rw [sub_sub]

theorem commute (a b : ℤ) {f g : Module.End K M} (h : Commute f g) : Commute (step a f) (step b g) := by
  change _ * _ = _ * _
  rw [multiply,multiply,h.eq,add_comm]

theorem bracket (a b : ℤ) (f g : Module.End K M) :
    Tower.bracket (step a f) (step b g) = step (a+b) (Tower.bracket f g) := by
  change step a f * step b g - step b g * step a f = _
  rw [multiply,multiply,add_comm b a]
  rfl

theorem opposite (t : Fin n) : degree i (.inl t) + degree i (.inr t) = 0 := by
  by_cases h : t=i <;> simp [degree,grade,h]

def raw : Weyl K n (ℤ → M) where
  x t := step (degree i (.inl t)) (P.x t)
  d t := step (degree i (.inr t)) (P.d t)
  xx _ _ := commute _ _ (P.xx _ _)
  dd _ _ := commute _ _ (P.dd _ _)
  dx a b := by
    rw [bracket,P.dx]
    by_cases h : a=b
    · subst b
      rw [ite_eq_left rfl,ite_eq_left rfl,add_comm,opposite]
      ext v j
      change v (j-0) = v j
      rw [sub_zero]
    · rw [ite_eq_right h,ite_eq_right h]; rfl

theorem act (z : Symbol n) : (raw P i).action z = step (degree i z) (P.action z) := by cases z <;> rfl

theorem shift (a b : ℤ) (f : Module.End K M) (x : M) :
    step a f (Pi.single b x) = Pi.single (b+a) (f x) := by
  funext j
  change f ((Pi.single b x : ℤ → M) (j-a)) = _
  simp only [Pi.single_apply,sub_eq_iff_eq_add]
  split <;> simp

end rRaw

/-!
## Initial classes of a weighted Weyl filtration
-/

section rFilter

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  (P : Weyl K n M) (i : Fin n)

structure Filtration where
  V : ℤ → Submodule K M
  mono : Monotone V
  action : ∀ (s : Symbol n) j, Set.MapsTo (P.action s) (V j) (V (j+degree i s))

namespace Filtration
variable {P i} (T : Filtration P i)

def lower : Submodule K (ℤ → M) where
  carrier := {u | ∀ j, u j ∈ T.V (j-1)}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' h k j := Submodule.add_mem _ (h j) (k j)
  smul_mem' a _ h j := Submodule.smul_mem _ a (h j)

theorem stable : (raw P i).Stable T.lower := by
  intro s u hu j
  rw [act]
  change P.action s (u (j-degree i s)) ∈ T.V (j-1)
  exact T.mono (by omega) (T.action s (j-degree i s-1) (hu (j-degree i s)))

abbrev ambient := (ℤ → M) ⧸ T.lower

def weyl : Weyl K n T.ambient := (raw P i).quotient T.lower T.stable

def symbol (j : ℤ) : M →ₗ[K] T.ambient := T.lower.mkQ.comp (LinearMap.single K (fun _ : ℤ => M) j)

theorem kernel (j : ℤ) : (T.symbol j).ker = T.V (j-1) := by
  ext x
  change T.lower.mkQ (Pi.single j x) = 0 ↔ _
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨fun h => ?_,fun h t => ?_⟩
  · simpa using h j
  · by_cases e : t=j
    · subst t; simpa using h
    · simp [e]

theorem multiply (s : Symbol n) (j : ℤ) (x : M) :
    T.weyl.action s (T.symbol j x) = T.symbol (j+degree i s) (P.action s x) := by
  change T.weyl.action s (T.lower.mkQ (Pi.single j x)) = _
  rw [weyl,Weyl.act_quotient,act,shift]
  rfl

def space := ⨆ j, (T.V j).map (T.symbol j)

theorem mem {j : ℤ} {x : M} (h : x ∈ T.V j) : T.symbol j x ∈ T.space :=
  (le_iSup (fun k => (T.V k).map (T.symbol k)) j) ⟨x,h,rfl⟩

theorem closed : T.weyl.Stable T.space := by
  intro s
  change T.space ≤ T.space.comap (T.weyl.action s)
  refine iSup_le fun j => ?_
  rintro _ ⟨x,h,rfl⟩
  rw [Submodule.mem_comap,T.multiply]
  exact T.mem (T.action s _ h)

abbrev Gr := ↥T.space

def gr : Weyl K n T.Gr := T.weyl.submodule T.space T.closed

end Filtration

end rFilter

/-!
## A uniform linear representative for grade classes
-/

section rMark

namespace Filtration
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
  {P : Weyl K n M} {i : Fin n} (T : Filtration P i)

def project : T.ambient →ₗ[K] T.Gr :=
  T.space.projectionOnto _ T.space.exists_isCompl.choose_spec

def mark (j : ℤ) := T.project.comp (T.symbol j)

theorem marks {j : ℤ} {v : M} (hv : v ∈ T.V j) : (T.mark j v).val = T.symbol j v :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left _ (⟨_,T.mem hv⟩ : T.Gr))

theorem zero_iff {j : ℤ} {v : M} (hv : v ∈ T.V j) : T.mark j v = 0 ↔ v ∈ T.V (j-1) := by
  rw [← T.kernel,LinearMap.mem_ker,← T.marks hv]
  exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩

theorem act_mark (s : Symbol n) {j : ℤ} {v : M} (hv : v ∈ T.V j) :
    T.gr.action s (T.mark j v) = T.mark (j + degree i s) (P.action s v) := by
  apply Subtype.ext
  rw [gr,Weyl.act_sub,T.marks hv,T.multiply,T.marks (T.action s j hv)]

theorem span (S : Submodule K T.Gr) (h : ∀ j v, v ∈ T.V j → T.mark j v ∈ S) : S = ⊤ := by
  have he : T.space ≤ S.map T.space.subtype := by
    refine iSup_le fun j => ?_
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,h j v hv,T.marks hv⟩
  apply top_unique
  intro v _
  obtain ⟨w,hw,eq⟩ := he v.prop
  exact (Subtype.ext eq : w=v) ▸ hw

theorem ext {N : Type} [AddCommGroup N] [Module K N] {f g : T.Gr →ₗ[K] N}
    (h : ∀ j v, v ∈ T.V j → f (T.mark j v) = g (T.mark j v)) : f = g :=
  sub_eq_zero.mp (LinearMap.ker_eq_top.mp (T.span (f-g).ker (fun j v hv => sub_eq_zero.mpr (h j v hv))))

end Filtration

end rMark

end
end SharpPeriods.SpecializationGraded
