module

public import PeriodDeligneRationalCurves

@[expose] public section

/-! # Quotients of effective mixed structures by subspaces of weight zero -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEffective
open Deligne DeligneGeometry RationalHodge
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} (M:Mixed L) (f:V→ₗ[ℂ]U)

structure Effective : Prop where
  negative : M.W (-1)=⊥
  zero : M.F 0=⊤

theorem Effective.low (e:Effective M) {n:ℤ} (h:n<0) : M.W n=⊥ :=
  bot_unique ((M.up (show n≤-1 by omega)).trans e.negative.le)
theorem Effective.flag (e:Effective M) (s:Bool) {p:ℤ} (h:p≤0) : M.flags.flag s p=⊤ := by
  have d : M.F p=⊤ := top_unique (e.zero.ge.trans (M.down h))
  cases s
  · exact d
  change (M.F p).comap _=⊤
  rw [d,Submodule.comap_top]

theorem Effective.neutral (e:Effective M) (s:Bool) {p:ℤ} (h:0<p) : M.flags.flag s p ⊓ M.W 0=⊥ := by
  refine bot_unique fun x hx => ?_
  have q : -x∈M.flags.flag (!s) (0+1-p) ⊓ M.W 0 := by
    rw [e.flag M _ (by omega),top_inf_eq]
    exact (M.W 0).neg_mem hx.2
  have z := (M.opposed 0).disjoint s p x hx (-x) q (by rw [add_neg_cancel];exact Submodule.zero_mem _)
  exact e.negative.le z

abbrev W := fun n => (M.W n).map f
abbrev F := fun p => (M.F p).map f
theorem up : Monotone (W M f) := fun _ _ h => Submodule.map_mono (M.up h)
theorem down : Antitone (F M f) := fun _ _ h => Submodule.map_mono (M.down h)
def flags (g:Hodge.Full P) := (Conjugation.lattice g).flags (F M f) (down M f)
variable (g:Hodge.Full P) (r:MapsTo f L P) (d:Surjective f) (a:f.ker≤M.W 0)

include r d in
theorem flags_eq (s:Bool) (p:ℤ) : (flags M f g).flag s p=(M.flags.flag s p).map f := by
  have j : (Conjugation.lattice M.full).Real (Conjugation.lattice g) f :=
    fun x => (RationalHodge.natural M.full g f (fun _ hx => integral _ (r hx)) x).symm
  have v : M.flags.Maps (flags M f g) f := j.maps (fun _ x h => ⟨x,h,rfl⟩)
  have t : M.flags.Strict (flags M f g) f := j.strict (fun _ _ h => h)
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mpr (v s p))
  intro x hx;obtain ⟨y,rfl⟩ := d x
  exact t s p y hx

include a in
theorem reflects {n:ℤ} (b:0≤n) {x:V} (h:f x∈W M f n) : x∈M.W n := by
  obtain ⟨y,hy,e⟩ := h
  have t : x-y∈M.W n := M.up b (a (show f (x-y)=0 by rw [map_sub,e,sub_self]))
  exact (sub_add_cancel x y) ▸ (M.W n).add_mem t hy

include r d a in
theorem joint {n:ℤ} (b:0≤n) (s:Bool) (p:ℤ) :
    (flags M f g).flag s p ⊓ W M f n=(M.flags.flag s p ⊓ M.W n).map f := by
  rw [flags_eq M f g r d]
  apply le_antisymm
  · rintro _ ⟨⟨v,hv,rfl⟩,w⟩
    exact ⟨v,⟨hv,reflects M f a b w⟩,rfl⟩
  exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)

end SharpPeriods.DeligneEffective


end

/-! ## Opposition on every weight of the quotient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEffective
open Deligne DeligneGeometry RationalHodge
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} (M:Mixed L) (f:V→ₗ[ℂ]U)
variable (g:Hodge.Full P) (r:MapsTo f L P) (d:Surjective f) (a:f.ker≤M.W 0) (t:Effective M)

include t in
theorem negative {n:ℤ} (z:n<0) : W M f n=⊥ := by rw [W,t.low M z,Submodule.map_bot]

include r d a t in
theorem opposed (n:ℤ) : Opposed (flags M f g) (W M f) n := by
  by_cases b:0≤n
  swap
  · apply DeligneGeometry.empty
    rw [negative M f t (by omega),negative M f t (by omega)]
  constructor
  · intro s p
    rw [joint M f g r d a b,joint M f g r d a b]
    have q := Submodule.map_mono (f:=f) ((M.opposed n).spans s p)
    rw [Submodule.map_sup,Submodule.map_sup] at q
    exact q
  intro s p x hx y hy h
  rw [joint M f g r d a b] at hx hy
  by_cases q:n=0
  · subst n
    by_cases e:0<p
    · rw [t.neutral M s e,Submodule.map_bot] at hx
      rw [show x=0 from hx]
      exact Submodule.zero_mem _
    rw [t.neutral M (!s) (by omega),Submodule.map_bot] at hy
    rwa [show y=0 from hy,add_zero] at h
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  rw [←map_add] at h
  exact ⟨u,(M.opposed n).disjoint s p u hu v hv (reflects M f a (by omega) h),rfl⟩

def descend : Mixed P where
  full := g
  W := W M f
  F := F M f
  down := down M f
  up := up M f
  bounds := by
    obtain ⟨u,hu⟩ := M.bounds.2
    exact ⟨⟨-1,negative M f t (by omega)⟩,⟨u,by rw [W,hu,Submodule.map_top,LinearMap.range_eq_top.mpr d]⟩⟩
  ends := by
    obtain ⟨u,hu⟩ := M.ends.2
    exact ⟨⟨0,by rw [F,t.zero,Submodule.map_top,LinearMap.range_eq_top.mpr d]⟩,⟨u,by rw [F,hu,Submodule.map_bot]⟩⟩
  rational i := DeligneRationalCurves.rational f r (M.rational i)
  opposed := opposed M f g r d a t

theorem maps : M.Maps (descend M f g r d a t) f where
  rational _ h := integral P (r h)
  weight _ x h := ⟨x,h,rfl⟩
  hodge _ x h := ⟨x,h,rfl⟩
theorem effective : Effective (descend M f g r d a t) :=
  ⟨negative M f t (by omega),by change F M f 0=⊤;rw [F,t.zero,Submodule.map_top,LinearMap.range_eq_top.mpr d]⟩

end SharpPeriods.DeligneEffective


end

/-! ## Uniqueness of the quotient and naturality under compatible maps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEffective
open Deligne DeligneGeometry RationalHodge
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} (M:Mixed L) (f:V→ₗ[ℂ]U)
variable (g:Hodge.Full P) (r:MapsTo f L P) (d:Surjective f) (a:f.ker≤M.W 0) (t:Effective M)

include d in
theorem unique {A B:Mixed P} (h:M.Maps A f) (q:M.Maps B f) : A=B :=
  Mixed.independent (fun n => ((h.identifies d n).2.symm.trans (q.identifies d n).2).le)
    (fun p => ((h.identifies d p).1.symm.trans (q.identifies d p).1).le)

include g r d a t in
theorem existsUnique : ∃!N:Mixed P,M.Maps N f :=
  ⟨descend M f g r d a t,maps M f g r d a t,fun _ h => unique M f d h (maps M f g r d a t)⟩

variable {A:Type} [AddCommGroup A] [Module ℂ A] {B:Set A} {R:Mixed B} {S:Mixed P}
include d in
theorem lift (x:M.Maps S f) {v:U→ₗ[ℂ]A} (r:MapsTo v P (fractions B))
    (s:M.Maps R (v.comp f)) : S.Maps R v where
  rational := r
  weight n := by
    rw [←(x.identifies d n).2]
    rintro _ ⟨y,hy,rfl⟩
    exact s.weight n hy
  hodge p := by
    rw [←(x.identifies d p).1]
    rintro _ ⟨y,hy,rfl⟩
    exact s.hodge p hy

structure Claims : Prop where
  quotient : ∀{V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} (M:Mixed L) (f:V→ₗ[ℂ]U),
    Hodge.Full P → MapsTo f L P → Surjective f → f.ker≤M.W 0 → Effective M → ∃!N:Mixed P,M.Maps N f
  neutral : ∀{V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} (M:Mixed L),
    Effective M → ∀(s:Bool) {p:ℤ},0<p → M.flags.flag s p ⊓ M.W 0=⊥
theorem verified : Claims := ⟨@existsUnique,@Effective.neutral⟩

end SharpPeriods.DeligneEffective
