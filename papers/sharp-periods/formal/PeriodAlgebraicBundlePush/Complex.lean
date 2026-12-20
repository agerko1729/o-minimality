module

public import PeriodAlgebraicBundlePush.Extension

@[expose] public section

/-! # Cohomology of a complex of Weyl modules -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush

open AlgebraicBundleGrowth
variable (K : Type) [Field K] (n : ℕ)

/-- A square-zero differential, on the sum of degrees of a complex.
Holonomicity on the sum implies it on Weyl-stable summands. -/
structure Complex where
  E : Type
  [add : AddCommGroup E]
  [scalar : Module K E]
  ops : Weyl K n E
  d : Module.End K E
  square : ∀ v, d (d v) = 0
  linear : Linear ops ops d

attribute [instance] Complex.add Complex.scalar

namespace Complex
variable {K n} (C : Complex K n)

abbrev Z := C.d.ker

def B := C.d.range.comap C.Z.subtype

def zops := C.ops.submodule C.Z C.linear.ker

theorem z_linear : Linear C.zops C.ops C.Z.subtype :=
  fun i v => (C.ops.act_sub _ _ i v).symm

theorem stable : C.zops.Stable C.B := C.z_linear.comap C.linear.range

abbrev H := C.Z ⧸ C.B

def op := C.zops.quotient C.B C.stable

abbrev cls : C.Z →ₗ[K] C.H := C.B.mkQ

theorem act : Linear C.zops C.op C.cls := C.zops.act_quotient C.B C.stable

theorem onto : Surjective C.cls := C.B.mkQ_surjective

theorem exact (v : C.Z) : C.cls v = 0 ↔ ∃ w, C.d w = v.val :=
  Submodule.Quotient.mk_eq_zero C.B

theorem equality (v w : C.Z) : C.cls v = C.cls w ↔ ∃ u, C.d u = v.val - w.val :=
  Submodule.Quotient.eq C.B

theorem of_terms (h : C.ops.Holonomic) : C.op.Holonomic := (h.submodule _ C.linear.ker).quotient C.B C.stable

variable {m : ℕ} (D : Complex K m) (f : C.E →ₗ[K] D.E)
    (hz : ∀ x ∈ C.Z, f x ∈ D.Z) (hb : ∀ x, f (C.d x) ∈ D.d.range)

def mapZ : C.Z →ₗ[K] D.Z := f.restrict hz

def map : C.H →ₗ[K] D.H :=
  C.B.mapQ D.B (C.mapZ D f hz) (by
    rintro x ⟨v,hv⟩
    change f (x : C.E) ∈ D.d.range
    change C.d v = x.val at hv
    rw [← hv]
    exact hb v)

theorem map_cls (x : C.Z) : C.map D f hz hb (C.cls x) = D.cls (C.mapZ D f hz x) := rfl

theorem equivariant (i : Symbol n) (j : Symbol m) (he : ∀ v, D.ops.action j (f v) = f (C.ops.action i v)) (x : C.H) :
    D.op.action j (C.map D f hz hb x) = C.map D f hz hb (C.op.action i x) := by
  obtain ⟨v,rfl⟩ := C.onto x
  rw [map_cls,D.act,C.act,map_cls]
  apply congrArg D.cls
  apply Subtype.ext
  have e (y : D.Z) : (D.zops.action j y).val = D.ops.action j y := (D.z_linear j y).symm
  rw [e]
  exact (he v).trans (congrArg f (C.z_linear i v))

def zero {M : Type} [AddCommGroup M] [Module K M] (P : Weyl K n M) : Complex K n where
  E := M
  ops := P
  d := 0
  square _ := rfl
  linear _ _ := map_zero _
end Complex

end SharpPeriods.AlgebraicBundlePush


end

/-! ## The relative de Rham cone in one variable -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush

open AlgebraicBundleGrowth
variable {K M N : Type} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {n : ℕ} (P : Weyl K n M) (Q : Weyl K n N)

def pair : Weyl K n (M × N) where
  x i := (P.x i).prodMap (Q.x i)
  d i := (P.d i).prodMap (Q.d i)
  xx i j := LinearMap.ext fun z => Prod.ext (DFunLike.congr_fun (P.xx i j).eq z.1) (DFunLike.congr_fun (Q.xx i j).eq z.2)
  dd i j := LinearMap.ext fun z => Prod.ext (DFunLike.congr_fun (P.dd i j).eq z.1) (DFunLike.congr_fun (Q.dd i j).eq z.2)
  dx i j := LinearMap.ext fun z => by
    change (P.d i (P.x j z.1) - P.x j (P.d i z.1),Q.d i (Q.x j z.2) - Q.x j (Q.d i z.2)) = _
    rw [P.dx_apply,Q.dx_apply]
    split <;> rfl

theorem pair_apply (i : Symbol n) (z : M × N) : (pair P Q).action i z = (P.action i z.1,Q.action i z.2) :=
  by cases i <;> rfl

def next : Symbol n → Symbol (n+1) := Sum.map Fin.succ Fin.succ

theorem next_apply (S : Weyl K (n+1) M) (i : Symbol n) : S.tail.action i = S.action (next i) :=
  by cases i <;> rfl

namespace Complex
variable (C : Complex K (n+1))

def flow := C.ops.d 0

theorem flow_d (v : C.E) : C.flow (C.d v) = C.d (C.flow v) := C.linear (.inr 0) v

theorem flow_act (i) (v : C.E) : C.ops.tail.action i (C.flow v) = C.flow (C.ops.tail.action i v) :=
  DFunLike.congr_fun (C.ops.invariant i).eq.symm v

def diff : Module.End K (C.E × C.E) :=
  (C.d.comp (LinearMap.fst _ _ _)).prod (C.flow.comp (LinearMap.fst _ _ _) - C.d.comp (LinearMap.snd _ _ _))

theorem diff_apply (v) : C.diff v = (C.d v.1, C.flow v.1 - C.d v.2) := rfl

abbrev cone : Complex K n where
  E := C.E × C.E
  ops := pair C.ops.tail C.ops.tail
  d := C.diff
  square v := by simp only [diff_apply,C.square,map_sub,C.flow_d,sub_zero,sub_self]; rfl
  linear i v := by
    simp only [pair_apply,diff_apply,map_sub,flow_act]
    rw [next_apply,C.linear,C.linear]

abbrev fst : C.cone.E →ₗ[K] C.E := LinearMap.fst _ _ _
abbrev inr : C.E →ₗ[K] C.cone.E := LinearMap.inr _ _ _

theorem fst_closed (v) (h : v ∈ C.cone.Z) : C.fst v ∈ C.Z := congrArg Prod.fst h

theorem fst_boundary (v) : C.fst (C.cone.d v) ∈ C.d.range := ⟨v.1,rfl⟩

theorem inr_closed (v) (h : v ∈ C.Z) : C.inr v ∈ C.cone.Z := by
  change (C.d 0, C.flow 0 - C.d v) = 0
  rw [map_zero,map_zero,show C.d v = 0 from h,sub_self]; rfl

theorem inr_boundary (v) : C.inr (C.d v) ∈ C.cone.d.range := by
  refine ⟨(0,-v),?_⟩
  change (C.d 0, C.flow 0 - C.d (-v)) = (0,C.d v)
  rw [map_zero,map_zero,map_neg,zero_sub,neg_neg]

def project := C.cone.map C C.fst C.fst_closed C.fst_boundary

def insert := C.map C.cone C.inr C.inr_closed C.inr_boundary

theorem project_eq (v : C.cone.Z) : C.project (C.cone.cls v) = C.cls ⟨v.val.1,C.fst_closed v v.property⟩ := rfl

theorem insert_eq (v : C.Z) : C.insert (C.cls v) = C.cone.cls ⟨(0,v.val),C.inr_closed v v.property⟩ := rfl

theorem linear_project : Linear C.cone.op C.op.tail C.project := by
  intro i v
  rw [next_apply]
  exact C.cone.equivariant C C.fst _ _ _ _ (fun x => by
    change C.ops.action _ _ = ((pair _ _).action i x).1
    rw [pair_apply,next_apply]; rfl) v

theorem linear_insert : Linear C.op.tail C.cone.op C.insert := by
  intro i v
  rw [next_apply]
  exact C.equivariant C.cone C.inr _ _ _ _ (fun x => by
    change (pair _ _).action i (0,x) = (0,C.ops.action _ x)
    rw [pair_apply,map_zero,next_apply]) v

end Complex

end SharpPeriods.AlgebraicBundlePush


end

/-! ## Exactness of the sequence of cohomology spaces -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush.Complex

open AlgebraicBundleGrowth
variable {K : Type} [Field K] {n : ℕ} (C : Complex K (n+1))

theorem flow_cls (v : C.Z) : C.op.d 0 (C.cls v) = C.cls (C.zops.d 0 v) := C.act (.inr 0) v

theorem lift (x : C.Z) (y : C.E) (h : C.flow x.val = C.d y) : (x.val,y) ∈ C.cone.Z := by
  change (C.d x.val, C.flow x.val - C.d y) = 0
  rw [show C.d x.val = 0 from x.property,h,sub_self]; rfl

theorem balance (v : C.cone.Z) : C.flow v.val.1 = C.d v.val.2 := sub_eq_zero.mp (congrArg Prod.snd v.property)

theorem right : C.project.range = (C.op.d 0).ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := C.cone.onto v
    rw [LinearMap.mem_ker,C.project_eq,C.flow_cls,C.exact]
    exact ⟨x.val.2,(C.balance x).symm⟩
  intro v hv
  obtain ⟨x,rfl⟩ := C.onto v
  rw [LinearMap.mem_ker,C.flow_cls,C.exact] at hv
  obtain ⟨y,hy⟩ := hv
  let z : C.cone.Z := ⟨_,C.lift x y hy.symm⟩
  exact ⟨C.cone.cls z,C.project_eq z⟩

theorem left : (C.op.d 0).range = C.insert.ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := C.onto v
    rw [LinearMap.mem_ker,C.flow_cls,C.insert_eq,C.cone.exact]
    refine ⟨(x.val,0),?_⟩
    change (C.d x.val,C.flow x.val - C.d 0) = (0,C.flow x.val)
    rw [show C.d x.val = 0 from x.property,map_zero,sub_zero]
  intro v hv
  obtain ⟨x,rfl⟩ := C.onto v
  rw [LinearMap.mem_ker,C.insert_eq,C.cone.exact] at hv
  obtain ⟨⟨a,b⟩,e⟩ := hv
  have ha : a ∈ C.Z := congrArg Prod.fst e
  have hb : C.flow a - C.d b = x.val := congrArg Prod.snd e
  refine ⟨C.cls ⟨a,ha⟩,?_⟩
  rw [flow_cls,C.equality]
  exact ⟨b,by change C.d b = C.flow a - x.val; rw [← hb,sub_sub_cancel]⟩

theorem middle : C.insert.range = C.project.ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,rfl⟩ := C.onto v
    rw [LinearMap.mem_ker,C.insert_eq,C.project_eq]
    exact map_zero _
  intro v hv
  obtain ⟨x,rfl⟩ := C.cone.onto v
  rw [LinearMap.mem_ker,C.project_eq,C.exact] at hv
  obtain ⟨t,ht⟩ := hv
  change C.d t = x.val.1 at ht
  let w := x.val.2 - C.flow t
  have hw : w ∈ C.Z := by
    change C.d (x.val.2 - C.flow t) = 0
    rw [map_sub,← C.flow_d,ht,C.balance,sub_self]
  refine ⟨C.cls ⟨w,hw⟩,?_⟩
  symm
  rw [insert_eq,C.cone.equality]
  refine ⟨(t,0),?_⟩
  change (C.d t,C.flow t - C.d 0) = (x.val.1-0,x.val.2-w)
  simp only [w,ht,map_zero,sub_zero,sub_sub_cancel]

end SharpPeriods.AlgebraicBundlePush.Complex


end

/-! ## Direct image in arbitrarily many relative coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundlePush.Complex

open AlgebraicBundleGrowth
variable {K : Type} [Field K] {n : ℕ} (C : Complex K (n+1))

abbrev Kernel := (C.op.d 0).ker
abbrev Coker := C.H ⧸ (C.op.d 0).range

def out : C.cone.H →ₗ[K] C.Kernel := C.project.codRestrict _ (fun v => C.right.le ⟨v,rfl⟩)

def into : C.Coker →ₗ[K] C.cone.H := (C.op.d 0).range.liftQ C.insert C.left.le

theorem into_eq (v : C.H) : C.into ((C.op.d 0).range.mkQ v) = C.insert v := rfl

theorem linear_out : Linear C.cone.op C.op.kernel C.out := by
  intro i v
  apply Subtype.ext
  exact (C.op.tail.act_sub _ _ i (C.out v)).trans (C.linear_project i v)

theorem linear_into : Linear C.op.cokernel C.cone.op C.into := by
  intro i v
  obtain ⟨w,rfl⟩ := (C.op.d 0).range.mkQ_surjective v
  have he : C.op.cokernel.action i ((C.op.d 0).range.mkQ w) = (C.op.d 0).range.mkQ (C.op.tail.action i w) :=
    C.op.tail.act_quotient _ _ i w
  rw [he,into_eq,into_eq]
  exact C.linear_insert i w

theorem into_injective : Injective C.into := by
  refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
  intro v hv
  obtain ⟨w,rfl⟩ := (C.op.d 0).range.mkQ_surjective v
  exact (Submodule.Quotient.mk_eq_zero _).mpr (C.left.ge hv)

theorem out_surjective : Surjective C.out := by
  intro x
  obtain ⟨v,hv⟩ := C.right.ge x.property
  exact ⟨v,Subtype.ext hv⟩

theorem sequence : C.into.range = C.out.ker := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨w,rfl⟩ := (C.op.d 0).range.mkQ_surjective v
    exact Subtype.ext (C.middle.le ⟨w,rfl⟩)
  intro x hx
  obtain ⟨v,hv⟩ := C.middle.ge (show C.project x = 0 from congrArg Subtype.val (show C.out x = 0 from hx))
  exact ⟨(C.op.d 0).range.mkQ v,hv⟩

theorem projection [CharZero K] (h : C.op.Holonomic) : C.cone.op.Holonomic :=
  extension C.linear_into C.linear_out C.sequence h.cokernel h.kernel

/-- Total relative de Rham differential, successively adding the
first remaining coordinate by exterior multiplication on the left. -/
def push (n : ℕ) : (r : ℕ) → Complex K (n+r) → Complex K n
  | 0, C => C
  | r+1, C => push n r C.cone

theorem direct [CharZero K] (n r : ℕ) (A : Complex K (n+r)) (h : A.op.Holonomic) :
    (push n r A).op.Holonomic := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih _ (A.projection h)

theorem direct_terms [CharZero K] (n r : ℕ) (A : Complex K (n+r)) (h : A.ops.Holonomic) :
    (push n r A).op.Holonomic := direct n r A (A.of_terms h)

def deRham {M : Type} [AddCommGroup M] [Module K M] (n r : ℕ) (P : Weyl K (n+r) M) := push n r (zero P)

theorem deRham_holonomic [CharZero K] {M : Type} [AddCommGroup M] [Module K M] (n r : ℕ) (P : Weyl K (n+r) M)
    (h : P.Holonomic) : (deRham n r P).op.Holonomic := direct_terms n r (zero P) h

end SharpPeriods.AlgebraicBundlePush.Complex
