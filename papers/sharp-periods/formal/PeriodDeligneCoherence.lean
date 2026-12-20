module

public import PeriodDeligneAdapted

@[expose] public section

/-! # Vanishing of coefficients in an algebraic basis is detected on geometric fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCoherence
open Module DeligneAdapted DeligneBiflag
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type}

variable (F:Family K n r I)
theorem detect (a:K) (u:∀x,F.at' x a=0) : a=0 := by
  by_contra h
  obtain ⟨x,g,_,_⟩ := F.general {a} (countable_singleton _) (fun p => h p.symm)
  exact g a (mem_singleton _) (u x)
theorem criterion {L U:Type} [CommRing L] [AddCommGroup U] [Module L U]
    (B:Basis (Fin r) L U) (s:Set (Fin r)) (v:U) : v∈Submodule.span L (B '' s) ↔
      ∀i,i∉s → B.equivFun v i=0 := by
  rw [B.mem_span_image]
  constructor
  · intro h i hi
    by_contra p
    exact hi (h (Finsupp.mem_support_iff.mpr p))
  intro g i hi
  by_contra p
  exact Finsupp.mem_support_iff.mp hi (g i p)

theorem change (B:Basis (Fin r) K (Column K r)) (x:I)
    (C:Basis (Fin r) ℂ (F.data x).V) (e:∀j,C j=F.eval x (B j)) (v:Column K r) :
    C.equivFun (F.eval x v)=F.at' x ∘ B.equivFun v := by
  apply C.equivFun.symm.injective
  rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply]
  conv_lhs => rw [←B.sum_equivFun v,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e]
  change (F.data x).frame (read (F.at' x) (_ • _))=_
  rw [scales,map_smul];rfl

structure Split where
  B : Basis (Fin r) K (Column K r)
  w : Indices n r
  f : Indices n r
  column : ∀j,B j∈F.W (w j).val⊓F.F (f j).val
  fiber : ∀x,∃C:Basis (Fin r) ℂ (F.data x).V,(∀j,C j=F.eval x (B j)) ∧ Adapted C w f (F.Wt x) (F.Hd x)

theorem unit (A:F.Frame) (e:IsUnit A.P.det) : ∃D:Split F,⇑D.B=A.P.col ∧ D.w=A.w ∧ D.f=A.f := by
  obtain ⟨B,v⟩ := DeligneAdapted.basis A.P e
  refine ⟨⟨B,A.w,A.f,by rw [v];exact A.column,fun x => ?_⟩,v,rfl,rfl⟩
  obtain ⟨C,w,p⟩ := A.spans x (e.map (F.at' x)).ne_zero
  exact ⟨C,by rw [v,w];exact fun _ => rfl,p⟩

end SharpPeriods.DeligneCoherence


end

/-! ## The joint steps are exactly the coordinate direct summands -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCoherence
open Module DeligneAdapted DeligneBiflag
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type}

namespace Split
variable {F:Family K n r I} (A:Split F) (j p:ℤ)
abbrev joint := Submodule.span K (A.B '' pick A.w A.f j p)
theorem inside : A.joint j p≤F.W j⊓F.F p := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨F.w hi.1 (A.column i).1,F.f hi.2 (A.column i).2⟩

theorem local_to_global {v:Column K r} (h:∀x,F.eval x v∈F.Wt x j⊓F.Hd x p) :
    v∈A.joint j p := by
  refine (criterion _ _ _).mpr fun i hi => detect F _ fun x => ?_
  obtain ⟨C,e,w⟩ := A.fiber x
  have t := (criterion C _ _).mp ((w j p).le (h x)) i hi
  rw [change F _ _ _ e] at t
  exact t

theorem computes : F.W j⊓F.F p=A.joint j p :=
  le_antisymm (fun _ h => A.local_to_global j p (fun x => F.forward x j p h)) (A.inside j p)
include A in
theorem equivalent (v:Column K r) : v∈F.W j⊓F.F p ↔ ∀x,F.eval x v∈F.Wt x j⊓F.Hd x p :=
  ⟨fun h x => F.forward x j p h,fun h => A.inside j p (A.local_to_global j p h)⟩

include A in
theorem full : F.W n=⊤ ∧ F.F 0=⊤ := by
  have t : F.W n⊓F.F 0=⊤ := top_unique (fun v _ => (A.equivalent n 0 v).mpr (by
    intro x;rw [show F.Wt x n=⊤ from (F.data x).top,show F.Hd x 0=⊤ from (F.data x).effective.zero]
    exact ⟨Submodule.mem_top,Submodule.mem_top⟩))
  exact ⟨top_unique (t.ge.trans inf_le_left),top_unique (t.ge.trans inf_le_right)⟩
theorem weight : F.W j=A.joint j 0 := by rw [←A.computes,A.full.2,inf_top_eq]
theorem hodge : F.F p=A.joint n p := by rw [←A.computes,A.full.1,top_inf_eq]
end Split

end SharpPeriods.DeligneCoherence


end

/-! ## The graded pieces of a simultaneous coordinate decomposition are free -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCoherence
open Module DeligneAdapted DeligneBiflag
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type}

variable {N:Type} [AddCommGroup N] [Module K N] (B:Basis (Fin r) K N)
abbrev span (s:Set (Fin r)) := Submodule.span K (B '' s)
abbrev grade (U L:Submodule K N) := U ⧸ (L.comap U.subtype)
omit [Algebra ℂ K]
theorem free (s:Set (Fin r)) : Module.Free K (span B s) := by
  have e : range (fun i:s => B i.val)=B '' s := by ext z;simp
  unfold span
  rw [←e]
  exact .of_basis (Basis.span (B.linearIndepOn s))

theorem internal (U L T:Submodule K N) (h:L⊔T=U) (q:Disjoint L T) :
    IsCompl (L.comap U.subtype) (T.comap U.subtype) := by
  refine ⟨Submodule.disjoint_def.mpr (fun v hv hw => Subtype.ext (Submodule.disjoint_def.mp q v.val hv hw)),
    codisjoint_iff_le_sup.mpr (fun x _ => ?_)⟩
  obtain ⟨v,hv,w,hw,e⟩ := Submodule.mem_sup.mp (h.ge x.prop)
  exact Submodule.mem_sup.mpr ⟨⟨v,h.le ((le_sup_left:L≤L⊔T) hv)⟩,hv,⟨w,h.le ((le_sup_right:T≤L⊔T) hw)⟩,hw,Subtype.ext e⟩

theorem union (s t:Set (Fin r)) : span B s⊔span B t=span B (s∪t) := by
  unfold span;rw [image_union,Submodule.span_union]
theorem disjoint {s t:Set (Fin r)} (e:Disjoint s t) : Disjoint (span B s) (span B t) := by
  apply Submodule.disjoint_def.mpr
  intro v a b
  apply B.equivFun.injective
  rw [map_zero]
  funext j
  by_cases u:j∈s
  · exact (criterion _ _ _).mp b j (Set.disjoint_left.mp e u)
  exact (criterion _ _ _).mp a j u
theorem quotient {s t:Set (Fin r)} (e:s⊆t) : Module.Free K (grade (span B t) (span B s)) := by
  let U := span B t
  let L := span B s
  let T := span B (t\s)
  have v : L ⊔ T=U := by rw [show L⊔T=span B (s∪(t\s)) from union B _ _,union_sdiff_cancel e]
  have d := internal U L T v (disjoint B (Set.disjoint_left.mpr (fun _ h g => g.2 h)))
  have a : T≤U := le_sup_right.trans v.le
  have : Module.Free K T := free B _
  let u : grade U L ≃ₗ[K] T := (Submodule.quotientEquivOfIsCompl _ _ d).trans (Submodule.comapSubtypeEquivOfLe a)
  exact Module.Free.of_equiv u.symm

end SharpPeriods.DeligneCoherence


end

/-! ## Double grades of the algebraic weight and Hodge filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCoherence
open Module DeligneAdapted DeligneBiflag
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type}

namespace Split
variable {F:Family K n r I} (A:Split F) (j p:ℤ)
abbrev high (F:Family K n r I) (j p:ℤ) := F.W j⊓F.F p
abbrev low (F:Family K n r I) (j p:ℤ) := high F (j-1) p ⊔ high F j (p+1)

include A
theorem free : Module.Free K (high F j p) := by
  rw [high,A.computes]
  exact DeligneCoherence.free _ _
theorem grades : Module.Free K (grade (high F j p) (low F j p)) := by
  unfold low
  unfold high
  rw [A.computes,A.computes,A.computes]
  have e : A.joint (j-1) p ⊔ A.joint j (p+1)=span A.B (pick A.w A.f (j-1) p∪pick A.w A.f j (p+1)) :=
    union _ _ _
  rw [e]
  apply quotient
  rintro i (⟨hi,hp⟩|⟨hi,hp⟩)
  · exact ⟨hi.trans (by omega),hp⟩
  exact ⟨hi,(show p≤p+1 by omega).trans hp⟩
end Split

structure Claims : Prop where
  algebraic : ∀{K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type} (F:Family K n r I) (A:F.Frame),
    IsUnit A.P.det → ∃D:Split F,⇑D.B=A.P.col ∧ D.w=A.w ∧ D.f=A.f
  free : ∀{K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type} {F:Family K n r I} (A:Split F) (j p:ℤ),
    F.W j⊓F.F p=A.joint j p ∧ Module.Free K (Split.high F j p) ∧
    Module.Free K (grade (Split.high F j p) (Split.low F j p)) ∧
    ∀v,v∈F.W j⊓F.F p ↔ ∀x,F.eval x v∈F.Wt x j⊓F.Hd x p

theorem verified : Claims :=
  ⟨@unit,fun A j p => ⟨A.computes j p,A.free j p,A.grades j p,A.equivalent j p⟩⟩

end SharpPeriods.DeligneCoherence
