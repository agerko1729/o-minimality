module

public import PeriodSpecializationGrades.Theorem

@[expose] public section

/-!
# Exactness of rational specialization
-/

namespace SharpPeriods.SpecializationNearby

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode SpecializationCanonical SpecializationRoots SpecializationGrades

set_option autoImplicit false

noncomputable section

/-!
## Representatives on specialization grades
-/

section nInit

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)

def mark (a : ℚ) (v : M) (h : v ∈ A.V a) : Gr A a := ⟨(above A a).mkQ v, v,h,rfl⟩

theorem surjective (a : ℚ) (w : Gr A a) : ∃ v, ∃ h : v ∈ A.V a,mark A a v h=w := by
  obtain ⟨v,hv,he⟩ := w.prop
  exact ⟨v,hv,Subtype.ext he⟩

theorem zero_iff {a : ℚ} {v : M} (h : v ∈ A.V a) : mark A a v h = 0 ↔ v ∈ above A a := by
  rw [← Submodule.Quotient.mk_eq_zero]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

theorem act (i : Symbol n) {a : ℚ} {v : M} (h : v ∈ A.V a) :
    (piece A a).action i (mark A a v h) = mark A a (P.tail.action i v) (tangent A a i _ h) := by
  apply Subtype.ext
  rw [piece,slice,Weyl.act_sub]
  exact P.tail.act_quotient _ _ i v

end nInit

/-!
## Linear maps between graded pieces
-/

section nMaps

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N}

structure Arrow (a b : ℚ) (f : M →ₗ[K] N) : Prop where
  step : MapsTo f (A.V a) (B.V b)
  high : MapsTo f (above A a) (above B b)

variable {A B} {a b : ℚ}

theorem moving (r : ℚ) (h : ∀ x, MapsTo f (A.V x) (B.V (x+r))) (e : b=a+r) : Arrow A B a b f := by
  subst b
  refine ⟨h a,?_⟩
  obtain ⟨c,hc,he⟩ := higher_step A a
  rw [he]
  exact fun _ hv => enter B (add_lt_add_left hc r) (h c hv)

namespace Arrow
variable (p : Arrow A B a b f)

def map : Gr A a →ₗ[K] Gr B b :=
  ((above A a).mapQ (above B b) f p.high).restrict (by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨f v,p.step hv,rfl⟩)

theorem applies {v : M} (hv : v ∈ A.V a) :
    p.map (mark A a v hv) = mark B b (f v) (p.step hv) := rfl

theorem linear (h : AlgebraicBundlePush.Linear P.tail Q.tail f) :
    AlgebraicBundlePush.Linear (piece A a) (piece B b) p.map := by
  intro i w
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  simp only [act,applies,h i v]

end Arrow

end nMaps

/-!
## Strict maps induce the natural morphism of grades
-/

section nInduced

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N}

variable [CharZero K] (hf : AlgebraicBundlePush.Linear P Q f) (a : ℚ)
include hf

theorem matching : Arrow A B a a f := moving 0 (fun c => by rw [add_zero]; exact preserves A B hf c) (add_zero _).symm

def induced := (matching A B hf a).map

theorem induced_apply {v : M} (hv : v ∈ A.V a) :
    induced A B hf a (mark A a v hv) = mark B a (f v) (preserves A B hf a hv) := rfl

theorem horizontal : AlgebraicBundlePush.Linear (piece A a) (piece B a) (induced A B hf a) := by
  refine (matching A B hf a).linear ?_
  rintro (i | i)
  · exact hf (.inl i.succ)
  · exact hf (.inr i.succ)

theorem high : (above A a).map f = f.range ⊓ above B a := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨⟨v,rfl⟩,(matching A B hf a).high hv⟩
  obtain ⟨b,hb,he⟩ := higher_step B a
  rw [he,← A.strict B hf b]
  exact Submodule.map_mono (enter A hb)

theorem onto (hs : Surjective f) : Surjective (induced A B hf a) := by
  intro w
  obtain ⟨v,hv,rfl⟩ := surjective B a w
  obtain ⟨u,hu,rfl⟩ : v ∈ (A.V a).map f := (A.onto B hf hs a).symm ▸ hv
  exact ⟨mark A a u hu,rfl⟩

theorem injective (hi : Injective f) : Injective (induced A B hf a) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro w hw
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  have he : f v ∈ (above A a).map f := by
    rw [high A B hf]
    exact ⟨⟨v,rfl⟩,(zero_iff B (preserves A B hf a hv)).mp hw⟩
  obtain ⟨u,hu,hh⟩ := he
  exact (zero_iff A hv).mpr (hi hh ▸ hu)

end nInduced

/-!
## Exactness of rational specialization
-/

section nExact

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ} {P : Weyl K (n+1) M}
variable (A : KM P)
variable {N : Type} [AddCommGroup N] [Module K N] {Q : Weyl K (n+1) N}
  (B : KM Q) {f : M →ₗ[K] N}

variable [CharZero K] {W : Type} [AddCommGroup W] [Module K W] {R : Weyl K (n+1) W}
  (C : KM R) {g : N →ₗ[K] W} (hf : AlgebraicBundlePush.Linear P Q f) (hg : AlgebraicBundlePush.Linear Q R g)
  (he : f.range = g.ker) (a : ℚ)
include he

theorem exact_sequence : (induced A B hf a).range = (induced B C hg a).ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx,rfl⟩ := surjective A a v
    have h : g (f x) = 0 := show f x ∈ g.ker from he ▸ ⟨x,rfl⟩
    rw [LinearMap.mem_ker,induced_apply,induced_apply,zero_iff,h]
    exact Submodule.zero_mem _
  intro w hw
  obtain ⟨v,hv,rfl⟩ := surjective B a w
  have hz : g v ∈ (above B a).map g := by
    rw [high B C hg a]
    exact ⟨⟨v,rfl⟩,(zero_iff C (preserves B C hg a hv)).mp hw⟩
  obtain ⟨u,hu,eq⟩ := hz
  have hd : v-u ∈ (A.V a).map f := by
    rw [A.strict B hf,he]
    exact ⟨by change g (v-u)=0; rw [map_sub,eq,sub_self],(B.V a).sub_mem hv (leaves B a hu)⟩
  obtain ⟨x,hx,h⟩ := hd
  refine ⟨mark A a x hx,Subtype.ext ?_⟩
  change (above B a).mkQ (f x) = (above B a).mkQ v
  rw [h,map_sub,show (above B a).mkQ u = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hu,sub_zero]

end nExact

end
end SharpPeriods.SpecializationNearby
