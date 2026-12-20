module

public import PeriodDeligneLayers
public import PeriodDeligneOrthocomplement

@[expose] public section

/-! # The map of two weight steps modulo the lower one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedMap
open Hodge RationalHodge DeligneGeometry DeligneLayers
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
  {L:Set V} {P:Set U} {M:Mixed L} {N:Mixed P} {f:V→ₗ[ℂ]U} (s:M.Maps N f) (a b:ℤ)

def step : M.W b→ₗ[ℂ]N.W b := (f.comp (M.W b).subtype).codRestrict (N.W b) (fun x => s.weight _ x.prop)
abbrev Space (M:Mixed L) (a b:ℤ) := grade (M.W a) (M.W b)
abbrev lattice (M:Mixed L) (a b:ℤ) := graded (M.W a) (M.W b) L
abbrev pr (M:Mixed L) (a b:ℤ) := projection (M.W a) (M.W b)
abbrev F (M:Mixed L) (a b:ℤ) := filtration (M.W a) (M.W b) M.F
abbrev Grade (M:Mixed L) (a b:ℤ) (n:ℕ) := Layer L (M.W a) (M.W b) M.F n
def map : Space M a b→ₗ[ℂ]Space N a b :=
  (low (M.W a) (M.W b)).mapQ (low (N.W a) (N.W b)) (step s b) (fun _ t => s.weight _ t)
theorem projection (x:M.W b) : map s a b (pr M a b x)=pr N a b (step s b x) := rfl
theorem hodge (p:ℤ) : F M a b p≤(F N a b p).comap (map s a b) := by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨step s b x,s.hodge p hx,rfl⟩
theorem rational : MapsTo (map s a b) (lattice M a b) (fractions (lattice N a b)) := by
  rw [lattice, lattice,frac_grade]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨step s b x,s.rational hx,rfl⟩
theorem onto (g:Surjective f) : Surjective (map s a b) := by
  intro v
  obtain ⟨x,rfl⟩ := (low (N.W a) (N.W b)).mkQ_surjective v
  have q := (s.strict b).2
  rw [LinearMap.range_eq_top.mpr g,inf_top_eq] at q
  obtain ⟨y,hy,h⟩ := q.ge x.prop
  exact ⟨pr M a b ⟨y,hy⟩,congrArg (pr N a b) (Subtype.ext h)⟩
theorem into (g:Injective f) : Injective (map s a b) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro v hv
  obtain ⟨x,rfl⟩ := (low (M.W a) (M.W b)).mkQ_surjective v
  have t : step s b x∈low (N.W a) (N.W b) := (Submodule.Quotient.mk_eq_zero _).mp (show pr N a b (step s b x)=0 from hv)
  obtain ⟨y,hy,h⟩ := (s.strict a).2.ge (show f x.val∈N.W a⊓f.range from ⟨t,⟨x.val,rfl⟩⟩)
  exact (Submodule.Quotient.mk_eq_zero _).mpr (show x.val∈M.W a from g h ▸ hy)

end SharpPeriods.DeligneGradedMap


end

/-! ## Polarizing a quotient by an orthogonal complement -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedMap
open Hodge RationalHodge DeligneGeometry DeligneLayers
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
  {L:Set V} {P:Set U} {M:Mixed L} {N:Mixed P} {f:V→ₗ[ℂ]U} (s:M.Maps N f) (a b:ℤ)

open FiniteHodge (Bil)
def Perp (A:Bil V) (f:V→ₗ[ℂ]U) (v:V) := ∀z∈f.ker,A v z=0
structure Descends (A:Bil V) (B:Bil U) (f:V→ₗ[ℂ]U) : Prop where
  hits : ∀u,∃v,Perp A f v ∧ f v=u
  pairing : ∃k:ℂ,k≠0 ∧ ∀x y,Perp A f x → Perp A f y → B (f x) (f y)=k*A x y
def Restricts (A:Bil V) (B:Bil U) (f:V→ₗ[ℂ]U) :=
  ∃k:ℂ,k≠0 ∧ ∀x y,A x y=k*B (f x) (f y)

variable (n:ℕ) (e:a=(n:ℤ)-1) (v:b=n)
include e v in
theorem descends (C:Grade M a b n) (g:Surjective f) (w:DeligneEffective.Effective N) :
    ∃D:Grade N a b n,Descends C.H.B D.H.B (map s a b) := by
  subst a
  subst b
  let q := map s (↑n-1) n
  have t : DeligneOrthocomplement.Map q C.polarization (N.gr_full n) (N.grF n) :=
    ⟨(N.pure n).opposed false,rational s _ _,hodge s _ _⟩
  have x := onto s (↑n-1) n g
  obtain ⟨B,m,hm,_,_,h⟩ := t.polarized x
  refine ⟨layer B (vanishes N w n),fun y => ?_,m,Nat.cast_ne_zero.mpr hm.ne',?_⟩
  · exact ⟨t.lift x y,(DeligneOrthocomplement.kills _ _ _).mp (t.inside x y),t.section_eq x y⟩
  have a (y) (hy:Perp C.H.B q y) : t.lift x (q y)=y := by
    let z:DeligneOrthocomplement.ortho C.polarization q :=
      ⟨y,(DeligneOrthocomplement.kills _ _ _).mpr hy⟩
    exact congrArg Subtype.val ((t.transfer x).symm_apply_apply z)
  intro u v hu hv
  change B.H.B (q u) (q v)=_
  erw [h,a u hu,a v hv,nsmul_eq_mul]
  rfl
include e v in
theorem restricts (D:Grade N a b n) (g:Injective f) (w:DeligneEffective.Effective M) :
    ∃C:Grade M a b n,Restricts C.H.B D.H.B (map s a b) := by
  subst a
  subst b
  let q := map s (↑n-1) n
  have t : DelignePolarizedSub.Embeds D.polarization q (M.gr_full n) (M.grF n) :=
    ⟨(M.pure n).opposed false,into s _ _ g,rational s _ _,hodge s _ _⟩
  obtain ⟨B,m,hm,_,_,h⟩ := t.polarized
  refine ⟨layer B (vanishes M w n),m,Nat.cast_ne_zero.mpr hm.ne',fun x y => ?_⟩
  change B.H.B x y=_
  erw [h,nsmul_eq_mul]
  rfl
end SharpPeriods.DeligneGradedMap


end

/-! ## The graded subquotient theorem -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGradedMap
open Hodge RationalHodge DeligneGeometry DeligneLayers
variable {V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
  {L:Set V} {P:Set U} {M:Mixed L} {N:Mixed P} {f:V→ₗ[ℂ]U} (s:M.Maps N f) (a b:ℤ)

structure Claims : Prop where
  transport : ∀{V U:Type} [AddCommGroup V] [AddCommGroup U] [Module ℂ V] [Module ℂ U]
    {L:Set V} {P:Set U} {M:Mixed L} {N:Mixed P} {f:V→ₗ[ℂ]U} (s:M.Maps N f)
    (a b:ℤ) (n:ℕ),a=(n:ℤ)-1 → b=n →
      (∀C:Grade M a b n,Surjective f → DeligneEffective.Effective N →
        ∃D:Grade N a b n,Descends C.H.B D.H.B (map s a b)) ∧
      (∀D:Grade N a b n,Injective f → DeligneEffective.Effective M →
        ∃C:Grade M a b n,Restricts C.H.B D.H.B (map s a b))
theorem verified : Claims := ⟨fun s a b n e v => ⟨descends s a b n e v,restricts s a b n e v⟩⟩

end SharpPeriods.DeligneGradedMap
