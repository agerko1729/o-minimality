module

public import PeriodAlgebraicBundleCurve.Cone

@[expose] public section

/-! # Comparison in a cyclic exact sequence -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable {K A B C D E F : Type} [Field K] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    [Module K A] [Module K B] [Module K C] [Module K D] [Module K E] [Module K F]
structure Triangle (a : A →ₗ[K] B) (b : B →ₗ[K] C) (c : C →ₗ[K] A) : Prop where
  ab : a.range = b.ker
  bc : b.range = c.ker
  ca : c.range = a.ker

namespace Triangle
variable {a : A →ₗ[K] B} {b : B →ₗ[K] C} {c : C →ₗ[K] A}
    {d : D →ₗ[K] E} {e : E →ₗ[K] F} {f : F →ₗ[K] D}
    (h : Triangle a b c) (i : Triangle d e f)
include h in
theorem next : Triangle b c a := ⟨h.bc,h.ca,h.ab⟩

variable (g : A →ₗ[K] D) (k : B →ₗ[K] E) (l : C →ₗ[K] F)
    (ha : ∀ x, k (a x) = d (g x)) (hb : ∀ x, l (b x) = e (k x)) (hc : ∀ x, g (c x) = f (l x))

include h i ha hb hc in
theorem last (hg : Bijective g) (hk : Bijective k) : Bijective l := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro y hy
    have hz : c y = 0 := hg.1 (by rw [hc,LinearMap.mem_ker.mp hy,map_zero,map_zero])
    obtain ⟨x,rfl⟩ := h.bc.ge hz
    have hz : e (k x) = 0 := (hb _).symm.trans hy
    obtain ⟨z,hz⟩ := i.ab.ge hz
    obtain ⟨t,rfl⟩ := hg.2 z
    have hx : a t = x := hk.1 ((ha _).trans hz)
    exact h.ab.le ⟨t,hx⟩
  intro y
  obtain ⟨t,ht⟩ := hg.2 (f y)
  have hz : a t = 0 := hk.1 (by rw [ha,ht,map_zero]; exact i.ca.le ⟨_,rfl⟩)
  obtain ⟨x,hx⟩ := h.ca.ge hz
  have wz : f (y - l x) = 0 := by rw [map_sub,← hc,hx,ht,sub_self]
  obtain ⟨z,hz⟩ := i.bc.ge wz
  obtain ⟨v,rfl⟩ := hk.2 z
  exact ⟨b v + x,by rw [map_add,hb,hz,sub_add_cancel]⟩

end Triangle

end SharpPeriods.AlgebraicBundleLine


end

/-! ## Functoriality and comparison of relative cones -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable {K : Type} [Field K] {k l m n : ℕ}
namespace Map
variable {A : Complex K k} {B : Complex K l} {C : Complex K m} {D : Complex K n}
    (f : Map A B) (g : Map C D) (p : Map A C) (q : Map B D)
theorem triangle : Triangle f.h f.insert f.project := ⟨f.ker_insert.symm,f.ker_project.symm,f.range_project⟩

def Commutes := ∀ x, q.f (f.f x) = g.f (p.f x)

namespace Commutes
variable {f g p q} (e : Commutes f g p q)
def cone : Map f.cone g.cone where
  f := p.f.prodMap q.f
  chain v := by
    change (C.d (p.f v.1),g.f (p.f v.1)-D.d (q.f v.2)) = (p.f (A.d v.1),q.f (f.f v.1-B.d v.2))
    rw [map_sub,p.chain,q.chain,e _]

include e in
theorem classes (x) : q.h (f.h x) = g.h (p.h x) := by
  obtain ⟨y,rfl⟩ := A.onto x
  exact congrArg D.cls (Subtype.ext (e y))

theorem insert (x) : e.cone.h (f.insert x) = g.insert (q.h x) := by
  obtain ⟨y,rfl⟩ := B.onto x
  rw [f.insert_eq,cls,cls,g.insert_eq]
  exact congrArg _ (Subtype.ext (Prod.ext (map_zero p.f) rfl))
theorem project (x) : p.h (f.project x) = g.project (e.cone.h x) := by
  obtain ⟨y,rfl⟩ := f.cone.onto x
  rfl

theorem source (hq : Bijective q.h) (he : Bijective e.cone.h) : Bijective p.h :=
  f.triangle.next.last g.triangle.next _ _ _ e.insert e.project e.classes hq he

theorem target (he : Bijective e.cone.h) (hp : Bijective p.h) : Bijective q.h :=
  f.triangle.next.next.last g.triangle.next.next _ _ _ e.project e.classes e.insert he hp

theorem relative (hp : Bijective p.h) (hq : Bijective q.h) : Bijective e.cone.h :=
  f.triangle.last g.triangle _ _ _ e.classes e.insert e.project hp hq
end Commutes
end Map

end SharpPeriods.AlgebraicBundleLine


end

/-! ## Excision for a cochain Mayer–Vietoris square -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable {K : Type} [Field K] {k l m n : ℕ}
namespace Map
variable {A : Complex K k} {B : Complex K l} {C : Complex K m} {D : Complex K n}
    {f : Map A B} {q : Map B D} {g : Map C D} {p : Map A C}

theorem identity_apply (x : A.H) : (identity A).h x = x := by
  obtain ⟨w,rfl⟩ := A.onto x
  rfl

namespace Commutes
variable (e : Commutes f g p q)
def mv : Map A (q.difference g).cone :=
  (q.difference g).include' (f.pair p) (fun v => sub_eq_zero.mpr (e v))

variable (q g)
def forget : Map (q.difference g).cone B := (first B C).comp (q.difference g).proj
abbrev double := (forget q g).cone

def extract : Map (double q g) g.cone where
  f :=
    { toFun v := (v.1.1.2, q.f v.2 - v.1.2)
      map_add' a b := Prod.ext rfl (by change q.f (a.2+b.2) - (a.1.2+b.1.2) = (q.f a.2-a.1.2)+(q.f b.2-b.1.2); rw [map_add]; abel)
      map_smul' c v := Prod.ext rfl (by change q.f (c • v.2) - c • v.1.2 = c • _; rw [map_smul,smul_sub]) }
  chain v := by
    refine Prod.ext rfl ?_
    change g.f v.1.1.2 - D.d (q.f v.2 - v.1.2) = q.f (v.1.1.1 - B.d v.2) - (q.f v.1.1.1 - g.f v.1.1.2 - D.d v.1.2)
    rw [map_sub,map_sub,q.chain]
    abel

theorem extraction : Bijective (extract q g).h := by
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro x hx
    obtain ⟨z,rfl⟩ := (double q g).onto x
    obtain ⟨⟨v,w⟩,e⟩ := (g.cone.exact _).mp hx
    have hv : C.d v = z.val.1.1.2 := congrArg Prod.fst e
    have hw : g.f v - D.d w = q.f z.val.2 - z.val.1.2 := congrArg Prod.snd e
    have hb : B.d z.val.2 = z.val.1.1.1 := ((forget q g).balance z).symm
    apply ((double q g).exact z).mpr
    refine ⟨(((z.val.2,v),-w),0),Prod.ext (Prod.ext (Prod.ext hb hv) ?_) ?_⟩
    · change q.f z.val.2 - g.f v - D.d (-w) = z.val.1.2
      rw [map_neg,sub_neg_eq_add,sub_add,hw,sub_sub_cancel]
    change z.val.2 - B.d 0 = z.val.2
    rw [map_zero,sub_zero]
  intro x
  obtain ⟨z,rfl⟩ := g.cone.onto x
  let v : (double q g).E := (((0,z.val.1),-z.val.2),0)
  have hv : v ∈ (double q g).Z := by
    change (((B.d 0,C.d z.val.1),q.f 0-g.f z.val.1-D.d (-z.val.2)),0-B.d 0) = 0
    have hz : C.d z.val.1 = 0 := (g.proj.z z).property
    rw [hz,map_zero,map_zero,map_neg,g.balance,zero_sub,sub_self,sub_self]
    rfl
  refine ⟨(double q g).cls ⟨v,hv⟩,?_⟩
  rw [cls]
  apply congrArg g.cone.cls
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change q.f 0 - -z.val.2 = z.val.2
  simp

variable {q g}
theorem square : Commutes f (forget q g) e.mv (identity B) := fun _ => rfl
theorem equality (x) : (extract q g).h (e.square.cone.h x) = e.cone.h x := by
  obtain ⟨z,rfl⟩ := f.cone.onto x
  rw [cls,cls,cls]
  apply congrArg g.cone.cls
  apply Subtype.ext
  exact Prod.ext rfl (sub_zero _)

theorem excision (h : Bijective e.mv.h) : Bijective e.cone.h := by
  have he := (extraction q g).comp (e.square.relative h (show Bijective (identity B).h by
    rw [show ⇑(identity B).h = id from funext identity_apply]; exact bijective_id))
  rw [show ⇑(extract q g).h ∘ ⇑e.square.cone.h = ⇑e.cone.h from funext e.equality] at he
  exact he
end Commutes
end Map

end SharpPeriods.AlgebraicBundleLine


end

/-! ## The Mayer–Vietoris comparison from cone excision -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleLine

variable {K : Type} [Field K] {k l m n : ℕ}
namespace Map.Commutes
variable {A : Complex K k} {B : Complex K l} {C : Complex K m} {D : Complex K n}
    {f : Map A B} {g : Map C D} {p : Map A C} {q : Map B D} (e : Commutes f g p q)
theorem descent (h : Bijective e.cone.h) : Bijective e.mv.h := by
  have he : Bijective e.square.cone.h := by
    constructor
    · exact fun _ _ a => h.1 ((e.equality _).symm.trans ((congrArg _ a).trans (e.equality _)))
    intro x
    obtain ⟨v,hv⟩ := h.2 ((extract q g).h x)
    exact ⟨v,(extraction q g).1 ((e.equality _).trans hv)⟩
  apply e.square.source _ he
  rw [show ⇑(identity B).h = id from funext identity_apply]; exact bijective_id
end Map.Commutes

end SharpPeriods.AlgebraicBundleLine
