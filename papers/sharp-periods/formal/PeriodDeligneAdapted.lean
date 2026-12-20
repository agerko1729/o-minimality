module

public import PeriodDeligneBiflag
public import PeriodDeligneCountable

@[expose] public section

/-! # Very general simultaneous lifting into intersections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAdapted
open Module DeligneGeometry DeligneEffective DeligneBiflag DeligneCountable DeligneLift
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ}

abbrev Point (K:Type) [CommRing K] [Algebra ℂ K] := K→ₐ[ℂ]ℂ
abbrev Column (K:Type) (r:ℕ) := Fin r→K
abbrev ModuleStep (K:Type) [CommRing K] (r:ℕ) := Submodule K (Column K r)
def read (x:Point K) : Column K r→ₗ[ℂ]Column ℂ r :=
  LinearMap.pi fun j => x.toLinearMap.comp (LinearMap.proj j)
theorem value (x:Point K) (u:Column K r) : read x u=x∘u := rfl
theorem scales (x:Point K) (a:K) (u:Column K r) : read x (a • u)=x a • read x u :=
  funext fun j => map_mul x a (u j)
theorem kernel (x:Point K) (u:Column K r) :
    read x u=0 ↔ u∈multiples (RingHom.ker x) (Column K r) := by
  constructor
  · intro h
    apply DeligneTensor.family
    intro j
    rw [multiples,Ideal.smul_eq_mul,Ideal.mul_top]
    exact congrFun h j
  intro h
  refine Submodule.smul_induction_on h ?_ (fun _ _ a b => by rw [map_add,a,b,add_zero])
  intro z hz v _
  rw [scales,show x z=0 from hz,zero_smul]

variable (A B:ModuleStep K r)
def left : (A×B)→ₗ[K]Column K r := A.subtype.comp (LinearMap.fst ..)
def difference : (A×B)→ₗ[K]Column K r := left A B-B.subtype.comp (LinearMap.snd ..)
abbrev apply (A:ModuleStep K r) (x:Point K) := (A.restrictScalars ℂ).map (read x)
theorem lift (x:Point K) (t:Lifts (difference A B) (RingHom.ker x)) :
    apply (A⊓B) x=apply A x ⊓ apply B x := by
  apply le_antisymm
  · rintro _ ⟨w,⟨a,b⟩,rfl⟩
    exact ⟨⟨w,a,rfl⟩,w,b,rfl⟩
  rintro _ ⟨⟨a,ha,rfl⟩,b,hb,e⟩
  let u:A×B := (⟨a,ha⟩,⟨b,hb⟩)
  have s : difference A B u∈multiples (RingHom.ker x) _ := by
    apply (kernel x _).mp
    change read x (a-b)=0
    rw [map_sub,e,sub_self]
  obtain ⟨c,v,hc,hv,y⟩ := t u s
  have eqn : v.1.val=v.2.val := sub_eq_zero.mp hv
  have w := (kernel x _).mpr (DeligneTensor.carries (left A B) _ y)
  change read x (c • a-v.1.val)=0 at w
  rw [map_sub,sub_eq_zero,scales] at w
  have h : v.1.val∈(A⊓B).restrictScalars ℂ := ⟨v.1.prop,eqn.symm ▸ v.2.prop⟩
  refine ⟨(x c)⁻¹ • v.1.val,Submodule.smul_mem _ _ h,?_⟩
  rw [map_smul,←w,inv_smul_smul₀ (show x c≠0 from hc)]

theorem general [IsDomain K] : ∃u:Set K,u.Countable ∧ 0∉u ∧
    ∀x:Point K,(∀a∈u,x a≠0) → apply (A⊓B) x=apply A x ⊓ apply B x := by
  obtain ⟨u,s,v,z⟩ := DeligneLift.avoid (difference A B) (DeligneCountable.finite K)
  exact ⟨u,s,v,fun x h => lift A B x (z _ (Set.disjoint_left.mpr h))⟩

end SharpPeriods.DeligneAdapted


end

/-! ## Fiber filtrations and a common basis at one very general point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAdapted
open Module DeligneGeometry DeligneEffective DeligneBiflag DeligneCountable DeligneLift
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ}

structure Fiber (n r:ℕ) where
  V : Type
  [group : AddCommGroup V]
  [scalar : Module ℂ V]
  L : Set V
  M : Mixed L
  effective : Effective M
  top : M.W n=⊤
  frame : Column ℂ r ≃ₗ[ℂ] V
attribute [instance] Fiber.group Fiber.scalar

namespace Fiber
variable (D:Fiber n r) (x:Point K)
abbrev image (A:ModuleStep K r) := (apply A x).map D.frame.toLinearMap
abbrev eval : Column K r→ₗ[ℂ]D.V := D.frame.toLinearMap.comp (read x)
theorem applied (A:ModuleStep K r) : D.image x A=(A.restrictScalars ℂ).map (D.eval x) :=
  (Submodule.map_comp ..).symm
theorem rank : finrank ℂ D.V=r := D.frame.finrank_eq.symm.trans (by simp [Column])
theorem seed : ∃(C:Basis (Fin r) ℂ D.V) (w f:Indices n r),Adapted C w f D.M.W D.M.F :=
  make D.M D.effective D.top D.rank
end Fiber

structure Family (K:Type) [CommRing K] [Algebra ℂ K] (n r:ℕ) (I:Type) where
  W : ℤ→ModuleStep K r
  F : ℤ→ModuleStep K r
  w : Monotone W
  f : Antitone F
  at' : I→Point K
  data : I→Fiber n r
  weight : ∀x j,(data x).image (at' x) (W j)≤(data x).M.W j
  hodge : ∀x p,(data x).image (at' x) (F p)≤(data x).M.F p
  general : ∀s:Set K,s.Countable → 0∉s → ∃x,(∀a∈s,at' x a≠0) ∧
    (∀j,(data x).image (at' x) (W j)=(data x).M.W j) ∧
    (∀p,(data x).image (at' x) (F p)=(data x).M.F p)

namespace Family
variable {I:Type} (F:Family K n r I)
abbrev Wt (x:I) := (F.data x).M.W
abbrev Hd (x:I) := (F.data x).M.F
abbrev eval (x:I) := (F.data x).eval (F.at' x)
theorem forward (x:I) (j p:ℤ) {v:Column K r} (h:v∈F.W j⊓F.F p) :
    F.eval x v∈F.Wt x j⊓F.Hd x p :=
  ⟨F.weight x j ⟨_,⟨_,h.1,rfl⟩,rfl⟩,F.hodge x p ⟨_,⟨_,h.2,rfl⟩,rfl⟩⟩

theorem generic [IsDomain K] (s:Set K) (t:s.Countable) (e:0∉s) :
    ∃x,(∀a∈s,F.at' x a≠0) ∧
      ∀j p,(F.data x).image (F.at' x) (F.W j⊓F.F p)=F.Wt x j⊓F.Hd x p := by
  choose u c d h using fun i:ℤ×ℤ => DeligneAdapted.general (F.W i.1) (F.F i.2)
  obtain ⟨x,hx,w,f⟩ := F.general (s∪⋃i,u i) (t.union (countable_iUnion c)) (by
    rintro (a|b)
    · exact e a
    obtain ⟨i,hi⟩ := mem_iUnion.mp b
    exact d i hi)
  refine ⟨x,fun a ha => hx a (Or.inl ha),fun j p => ?_⟩
  unfold Fiber.image
  rw [h (j,p) _ (fun a ha => hx a (Or.inr (mem_iUnion.mpr ⟨(j,p),ha⟩))),
    Submodule.map_inf _ (F.data x).frame.injective]
  exact congrArg₂ (· ⊓ ·) (w j) (f p)
end Family

end SharpPeriods.DeligneAdapted


end

/-! ## An invertible matrix of algebraic sections on a principal open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAdapted
open Module DeligneGeometry DeligneEffective DeligneBiflag DeligneCountable DeligneLift
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ}

abbrev Mat (K:Type) (r:ℕ) := Matrix (Fin r) (Fin r) K
omit [Algebra ℂ K] in
theorem basis (P:Mat K r) (u:IsUnit P.det) : ∃B:Basis (Fin r) K (Column K r),⇑B=P.col := by
  let b := Pi.basisFun K (Fin r)
  refine ⟨b.map (Matrix.toLinearEquiv b P u),funext fun j => ?_⟩
  rw [Basis.map_apply,Matrix.toLinearEquiv_apply,Matrix.toLin_self]
  funext i
  simp [b,Pi.basisFun_apply,Pi.single_apply,Matrix.col]

namespace Family
variable {I:Type} (F:Family K n r I) (x:I) (P:Mat K r)
def list : Fin r→(F.data x).V := F.eval x ∘ P.col
theorem seed (e:LinearIndependent ℂ (F.list x P)) : F.at' x P.det ≠ 0 := by
  let T := (F.at' x).toRingHom.mapMatrix P
  have u : LinearIndependent ℂ T.col := LinearIndependent.of_comp (F.data x).frame.toLinearMap e
  have h := Matrix.isUnit_iff_isUnit_det T |>.mp (Matrix.linearIndependent_col_iff_isUnit.mp u)
  change (F.at' x).toRingHom P.det≠0
  rw [RingHom.map_det]
  exact h.ne_zero

theorem candidates (e:F.at' x P.det≠0) : ∃C:Basis (Fin r) ℂ (F.data x).V,⇑C=F.list x P := by
  let T := (F.at' x).toRingHom.mapMatrix P
  have h : IsUnit T.det := isUnit_iff_ne_zero.mpr ((RingHom.map_det (F.at' x).toRingHom P) ▸ e)
  obtain ⟨C,q⟩ := basis T h
  refine ⟨C.map (F.data x).frame,funext fun j => ?_⟩
  rw [Basis.map_apply,q]
  rfl

structure Frame where
  P : Mat K r
  w : Indices n r
  f : Indices n r
  nonzero : P.det≠0
  column : ∀j,P.col j ∈ F.W (w j).val ⊓ F.F (f j).val
  spans : ∀x,F.at' x P.det≠0 → ∃C:Basis (Fin r) ℂ (F.data x).V,
    ⇑C=F.list x P ∧ Adapted C w f (F.Wt x) (F.Hd x)

theorem prepare (h:∀j p,(F.data x).image (F.at' x) (F.W j⊓F.F p)=F.Wt x j⊓F.Hd x p) :
    ∃A:F.Frame,F.at' x A.P.det≠0 := by
  obtain ⟨C,w,f,u⟩ := (F.data x).seed
  have t (j:Fin r) : ∃v∈F.W (w j).val ⊓ F.F (f j).val,F.eval x v=C j := by
    have a : C j∈(F.data x).image (F.at' x) (F.W (w j).val⊓F.F (f j).val) := by
      rw [h,show F.Wt x _⊓F.Hd x _=_ from u _ _]
      exact Submodule.subset_span ⟨j,⟨le_rfl,le_rfl⟩,rfl⟩
    rw [Fiber.applied] at a
    exact a
  choose v hv c using t
  let Q : Mat K r := fun i j => v j i
  have b : F.list x Q=C := funext c
  have g : F.at' x Q.det≠0 := F.seed x Q (b.symm ▸ C.linearIndependent)
  refine ⟨⟨Q,w,f,fun d => g (by rw [d,map_zero]),hv,?_⟩,g⟩
  intro y z
  obtain ⟨D,t⟩ := F.candidates y Q z
  refine ⟨D,t,propagate _ _ (F.data x).effective (F.data y).effective (F.data x).top (F.data y).top
    C D w f u (fun j => ?_)⟩
  rw [t];exact F.forward y _ _ (hv j)
end Family

end SharpPeriods.DeligneAdapted


end

/-! ## Every joint cohomology step specializes on the same Zariski open -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAdapted
open Module DeligneGeometry DeligneEffective DeligneBiflag DeligneCountable DeligneLift
variable {K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ}

namespace Family
variable {I:Type} (F:Family K n r I)
theorem choose [IsDomain K] (s:Set K) (t:s.Countable) (e:0∉s) :
    ∃(A:F.Frame) (x:I),F.at' x A.P.det≠0 ∧ ∀a∈s,F.at' x a≠0 := by
  obtain ⟨x,h,u⟩ := F.generic s t e
  obtain ⟨A,v⟩ := F.prepare x u
  exact ⟨A,x,v,h⟩
theorem exists_frame [IsDomain K] : Nonempty F.Frame :=
  let ⟨A,_,_,_⟩ := F.choose ∅ countable_empty (by simp)
  ⟨A⟩

namespace Frame
variable {F} (A:F.Frame) {x:I} (h:F.at' x A.P.det≠0)
include h in
theorem joint (j p:ℤ) : (F.data x).image (F.at' x) (F.W j⊓F.F p)=F.Wt x j⊓F.Hd x p := by
  rw [Fiber.applied]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    exact F.forward x j p hz
  obtain ⟨C,e,b⟩ := A.spans x h
  rw [b,e]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,⟨a,c⟩,rfl⟩
  exact ⟨A.P.col i,⟨F.w a (A.column i).1,F.f c (A.column i).2⟩,rfl⟩

include h in
theorem steps (p:ℤ) : (F.data x).image (F.at' x) (F.W p)=F.Wt x p ∧
    (F.data x).image (F.at' x) (F.F p)=F.Hd x p := by
  have v := A.joint h p 0
  have w := A.joint h n p
  rw [show F.Hd x 0=⊤ from (F.data x).effective.zero,inf_top_eq] at v
  rw [show F.Wt x n=⊤ from (F.data x).top,top_inf_eq] at w
  refine ⟨le_antisymm (F.weight x p) ?_,le_antisymm (F.hodge x p) ?_⟩
  · rw [←v,Fiber.applied,Fiber.applied];exact Submodule.map_mono (fun _ t => t.1)
  rw [←w,Fiber.applied,Fiber.applied];exact Submodule.map_mono (fun _ t => t.2)
end Frame
end Family

structure Claims : Prop where
  frame : ∀{K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type} (F:Family K n r I)
    [IsDomain K],Nonempty F.Frame
  joint : ∀{K:Type} [CommRing K] [Algebra ℂ K] {r n:ℕ} {I:Type} {F:Family K n r I}
    (A:F.Frame) {x:I}, F.at' x A.P.det≠0 → ∀j p,(F.data x).image (F.at' x) (F.W j⊓F.F p)=F.Wt x j⊓F.Hd x p
theorem verified : Claims := ⟨@Family.exists_frame,@Family.Frame.joint⟩

end SharpPeriods.DeligneAdapted
