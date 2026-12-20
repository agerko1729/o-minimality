module

public import PeriodDeligneGradedPolarization
public import PeriodDeligneDimension
public import PeriodDeligneDepth
public import PeriodPureTransfer.Polarization
public import PeriodDeligneTransport

@[expose] public section

/-! # A polarized layer with prescribed induced filtrations -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLayers
open Hodge Hodge.Decomposition PureDegeneration
open MixedStrictness (level)
open DeligneGeometry RationalHodge
variable {V:Type} [AddCommGroup V] [Module ℂ V] (L:Set V)
   (U T:Submodule ℂ V) (F:ℤ→Submodule ℂ V) (n:ℕ)

abbrev projection := (low U T).mkQ
abbrev filtration (p:ℤ) := ((F p).comap T.subtype).map (projection U T)
theorem induces (v:T) (p:ℤ) :
    v.val∈U⊔T⊓F p ↔ projection U T v∈filtration U T F p := by
  constructor
  · intro a
    obtain ⟨u,hu,t,ht,h⟩ := Submodule.mem_sup.mp a
    let y:T := ⟨t,ht.1⟩
    refine ⟨y,ht.2,?_⟩
    symm
    apply sub_eq_zero.mp
    rw [←map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change v.val-t∈U
    rwa [←h,add_sub_cancel_right]
  rintro ⟨y,hy,he⟩
  have a : v-y∈low U T := (Submodule.Quotient.mk_eq_zero _).mp (show projection U T (v-y)=0 by
    rw [map_sub,he,sub_self])
  exact Submodule.mem_sup.mpr ⟨v.val-y.val,a,y.val,⟨y.prop,hy⟩,sub_add_cancel ..⟩

structure Layer where
  full : Full (graded U T L)
  H : HodgeStructure (grade U T) n
  real : H.conjugate=conjugate full
  integral : ∀a∈graded U T L,∀b∈graded U T L,H.B a b∈ZC
  steps : ∀p,filtration U T F p=H.pure.tail (level n 0 p)

variable {L U T F n} (C:Layer L U T F n)
namespace Layer
def polarization : Polarized C.full n (filtration U T F) := ⟨n,0,by omega,C.H,C.real,C.integral,C.steps⟩
theorem membership (j:ℕ) (h:j≤n+1) (v:T) :
    v.val∈U⊔T⊓F (0+(j:ℤ)) ↔ projection U T v∈C.H.pure.tail j := by
  rw [induces,C.steps,show level n 0 (0+(j:ℤ))=j by unfold level;omega]
theorem conjugation : Fixes (graded U T (fractions L)) C.H.conjugate := by
  rw [C.real,←frac_grade]
  exact fractions_fixed _
theorem rational (a) (h:a∈graded U T (fractions L)) (b) (e:b∈graded U T (fractions L)) :
    ∃c:ℚ,C.H.B a b=c := by
  rw [←frac_grade] at h e
  exact C.polarization.rational a h b e
end Layer

def layer {u:Full (graded U T L)} (A:Polarized u n (filtration U T F))
    (v:∀p:ℤ,n<p→filtration U T F p=⊥) : Layer L U T F n :=
  ⟨u,DeligneDepth.structure_ A v,A.real,A.integral,DeligneDepth.tail A v⟩
theorem vanishes (M:Mixed L) (e:DeligneEffective.Effective M) (j:ℕ) (p:ℤ) (hp:j<p) :
    filtration (M.prev j) (M.W j) M.F p=⊥ := by
  apply bot_unique
  rintro _ ⟨x,hx,rfl⟩
  have a : x=0 := Subtype.ext ((DeligneDimension.vanishes M e j hp).le ⟨hx,x.prop⟩)
  rw [a,map_zero]
  exact Submodule.zero_mem _
theorem construct (M:Mixed L) (e:DeligneEffective.Effective M) (j:ℕ)
    (a:DeligneGradedPolarization.Polarizable M j) : Nonempty (Layer L (M.prev j) (M.W j) M.F j) :=
  ⟨layer a.some (vanishes M e j)⟩

end SharpPeriods.DeligneLayers


end

/-! ## Integral changes of coordinates preserve polarized layers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLayers
open Hodge Hodge.Decomposition PureDegeneration
open MixedStrictness (level)
open DeligneGeometry RationalHodge
variable {V:Type} [AddCommGroup V] [Module ℂ V] (L:Set V)
   (U T:Submodule ℂ V) (F:ℤ→Submodule ℂ V) (n:ℕ)

variable {L U T F n} {W:Type} [AddCommGroup W] [Module ℂ W] {K:Set W}
    {U' T':Submodule ℂ W} {F':ℤ→Submodule ℂ W} (f:V≃ₗ[ℂ]W)
    (r:Agrees f U U') (s:Agrees f T T') (t:∀p,Agrees f (F p) (F' p)) (a:Agrees f L K)

include t in
theorem move (p:ℤ) :
    (filtration U T F p).map (RationalHodge.map f r s).toLinearMap=filtration U' T' F' p := by
  let q := RationalHodge.restrict f s
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨q x,(t p x.val).mpr hx,rfl⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨x,rfl⟩ := q.surjective v
  exact ⟨_,⟨x,(t p x.val).mp hv,rfl⟩,rfl⟩

variable (C:Layer L U T F n)
def Layer.push : Layer K U' T' F' n := by
  let m := RationalHodge.map f r s
  have v := maps f r s a
  have h := DeligneTransport.full m.symm (DeligneTransport.back m v) C.full
  let D := PureTransfer.push C.full h m (fun x => (v x).symm) C.polarization
  exact ⟨h,D.H,D.real,D.integral,fun p => (move f r s t p).symm.trans (D.steps p)⟩

theorem Layer.push_eq (x y:grade U T) :
    (C.push f r s t a).H.B (RationalHodge.map f r s x) (RationalHodge.map f r s y)=C.H.B x y :=
  PureTransfer.form_eval C.full (RationalHodge.map f r s) C.polarization x y

include a in
theorem Layer.real_eq (B:Layer K U' T' F' n) (x:grade U T) :
    B.H.conjugate (RationalHodge.map f r s x)=RationalHodge.map f r s (C.H.conjugate x) := by
  rw [B.real,C.real]
  exact PureTransfer.compatible _ _ _ (fun y => (maps f r s a y).symm) x

structure Claims : Prop where
  build : ∀{V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V} (M:Mixed L),
    DeligneEffective.Effective M → ∀j:ℕ,DeligneGradedPolarization.Polarizable M j →
      Nonempty (Layer L (M.prev j) (M.W j) M.F j)
  transport : ∀{V W:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {L:Set V} {K:Set W} {U T:Submodule ℂ V} {U' T':Submodule ℂ W}
    {F:ℤ→Submodule ℂ V} {F':ℤ→Submodule ℂ W} {n:ℕ} (f:V≃ₗ[ℂ]W)
    (r:Agrees f U U') (s:Agrees f T T'), (∀p,Agrees f (F p) (F' p)) → Agrees f L K →
    ∀C:Layer L U T F n,∃B:Layer K U' T' F' n,
      ∀x y:grade U T,B.H.B (RationalHodge.map f r s x) (RationalHodge.map f r s y)=C.H.B x y
theorem verified : Claims := ⟨@construct,fun f r s t a C => ⟨C.push f r s t a,C.push_eq f r s t a⟩⟩

end SharpPeriods.DeligneLayers
