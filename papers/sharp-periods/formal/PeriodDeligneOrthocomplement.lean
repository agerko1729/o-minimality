module

public import PeriodDeligneEquations

@[expose] public section

/-! # The kernel of a pure Hodge morphism respects the decomposition -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthocomplement
open Hodge Hodge.Decomposition RationalHodge PureDegeneration Module
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {G:ℤ→Submodule ℂ V} {F:ℤ→Submodule ℂ U} (A:Polarized v k G) (f:V→ₗ[ℂ]U)
structure Map (f:V→ₗ[ℂ]U) (A:Polarized v k G) (u:Full P) (F:ℤ→Submodule ℂ U) : Prop where
  opposed : Opposed u k F
  rational : MapsTo f L (fractions P)
  filtered : ∀p,G p≤(F p).comap f

abbrev Parts := A.H.pure.Parts
abbrev entry (x:Parts A) (i:Fin (A.depth+1)) : V := (x i).val
abbrev upper (x:Parts A) (j:ℕ) := ∑i:Fin (A.depth+1),if j ≤ i.val then entry A x i else 0
abbrev lower (x:Parts A) (j:ℕ) := ∑i:Fin (A.depth+1),if j ≤ i.val then 0 else entry A x i

theorem total (x:Parts A) (j:ℕ) : upper A x j+lower A x j=A.H.pure.sum x := by
  unfold upper lower
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by split <;> simp)
theorem up (x:Parts A) (p:ℤ) : upper A x (MixedStrictness.level A.depth A.shift p)∈G p := by
  rw [A.steps]
  apply Submodule.sum_mem
  intro i _
  split
  · exact (le_iSup₂ (f:=fun (i:Fin (A.depth+1)) (_:MixedStrictness.level A.depth A.shift p ≤ i.val) => A.H.H i) i ‹_›) (x i).prop
  exact Submodule.zero_mem _
theorem down (x:Parts A) (p:ℤ) :
    lower A x (MixedStrictness.level A.depth A.shift p)∈(G (k+1-p)).comap (conjugate v) := by
  let t := MixedStrictness.level A.depth A.shift p
  have q : t+MixedStrictness.level A.depth A.shift (k+1-p)=A.depth+1 := by
    have := A.weight
    unfold t MixedStrictness.level
    omega
  rw [A.steps,←A.real,MixedStrictness.reverse _ _ _ q]
  apply Submodule.sum_mem
  intro i _
  split
  · exact Submodule.zero_mem _
  exact (le_iSup₂ (f:=fun (i:Fin (A.depth+1)) (_:i.val<t) => A.H.H i) i (lt_of_not_ge ‹_›)) (x i).prop

end SharpPeriods.DeligneOrthocomplement


end

/-! ## Projection of a preimage to one Hodge step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthocomplement
open Hodge Hodge.Decomposition RationalHodge PureDegeneration Module
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {G:ℤ→Submodule ℂ V} {F:ℤ→Submodule ℂ U} (A:Polarized v k G) (f:V→ₗ[ℂ]U)
theorem difference (x:Parts A) (i:Fin (A.depth+1)) :
    lower A x (i.val+1)-lower A x i.val=entry A x i := by
  unfold lower
  rw [←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have : j.val≠i.val := fun t => h (Fin.ext t)
    by_cases e:i.val≤j.val
    · rw [ite_eq_left (by omega),ite_eq_left e,sub_self]
    rw [ite_eq_right (by omega),ite_eq_right e,sub_self]
  simp

namespace Map
variable {f A} (s:Map f A u F)
include s
theorem conjugate' (x:V) : conjugate u (f x)=f (conjugate v x) := natural v u f s.rational x
theorem cut (x:Parts A) (p:ℤ) (t:f (A.H.pure.sum x)∈F p) :
    lower A x (MixedStrictness.level A.depth A.shift p)∈f.ker := by
  let j := MixedStrictness.level A.depth A.shift p
  let y := lower A x j
  have d : f y ∈ F p := by
    have a : f (upper A x j)∈F p := s.filtered _ (up A x p)
    rw [←total A x j,map_add] at t
    simpa only [add_sub_cancel_left] using (F p).sub_mem t a
  have h : conjugate u (f y)∈F (k+1-p) := by rw [s.conjugate'];exact s.filtered _ (down A x p)
  exact Submodule.disjoint_def.mp (s.opposed p).disjoint (f y) d h

theorem kernel (x:Parts A) (t:A.H.pure.sum x∈f.ker) (i:Fin (A.depth+1)) : entry A x i∈f.ker := by
  have u (j) (h:j≤A.depth+1) : lower A x j∈f.ker := by
    rw [←DelignePolarizedSub.level A j h]
    exact s.cut x _ (by rw [LinearMap.mem_ker.mp t];exact Submodule.zero_mem _)
  rw [←difference]
  exact f.ker.sub_mem (u _ i.isLt) (u _ i.isLt.le)
end Map

end SharpPeriods.DeligneOrthocomplement


end

/-! ## The polarization is nondegenerate on the kernel -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthocomplement
open Hodge Hodge.Decomposition RationalHodge PureDegeneration Module
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {G:ℤ→Submodule ℂ V} {F:ℤ→Submodule ℂ U} (A:Polarized v k G) (f:V→ₗ[ℂ]U)
abbrev test := f.ker.subtype.dualMap.comp A.H.B
abbrev ortho := (test A f).ker
theorem kills (x:V) : x∈ortho A f ↔ ∀y∈f.ker,A.H.B x y=0 :=
  ⟨fun h y hy => DFunLike.congr_fun h ⟨y,hy⟩,fun t => LinearMap.ext fun y => t _ y.prop⟩
theorem read (x:Parts A) (i:Fin (A.depth+1)) {y:V} (hy:y∈A.H.H i.rev) :
    A.H.B (A.H.pure.sum x) y=A.H.B (entry A x i) y := by
  change A.H.B (∑j,entry A x j) y=_
  rw [map_sum,LinearMap.sum_apply]
  refine Finset.sum_eq_single i (fun j _ e => ?_) (by simp)
  exact A.H.pairs j _ (fun q => e (Fin.rev_injective q)) _ (x j).prop _ hy

namespace Map
variable {f A} (s:Map f A u F)
include s
theorem orthogonal (x:Parts A) (t:A.H.pure.sum x∈ortho A f) (i:Fin (A.depth+1)) :
    entry A x i∈ortho A f := by
  refine (kills A f _).mpr fun y hy => ?_
  obtain ⟨z,rfl⟩ := A.H.pure.onto y
  change A.H.B (entry A x i) (∑j,entry A z j)=0
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h:i.rev=j
  · subst j
    rw [←read A x i (z i.rev).prop]
    exact (kills A f _).mp t _ (s.kernel z hy i.rev)
  exact A.H.pairs i j h _ (x i).prop _ (z j).prop

theorem separates : Disjoint f.ker (ortho A f) := by
  refine Submodule.disjoint_def.mpr fun x h t => ?_
  obtain ⟨z,rfl⟩ := A.H.pure.onto x
  change ∑i,entry A z i=0
  refine Finset.sum_eq_zero fun i _ => ?_
  let w := entry A z i
  have a : A.H.conjugate w∈f.ker := by
    rw [LinearMap.mem_ker,A.real,←s.conjugate',LinearMap.mem_ker.mp (s.kernel z h i),map_zero]
  by_contra! e
  have p := A.H.positive i w (z i).prop e
  rw [(kills A f w).mp (s.orthogonal z t i) _ a,mul_zero] at p
  exact lt_irrefl _ p
end Map

end SharpPeriods.DeligneOrthocomplement


end

/-! ## The orthogonal splitting is compatible with every Hodge step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthocomplement
open Hodge Hodge.Decomposition RationalHodge PureDegeneration Module
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {G:ℤ→Submodule ℂ V} {F:ℤ→Submodule ℂ U} (A:Polarized v k G) (f:V→ₗ[ℂ]U)
namespace Map
variable {f A} (s:Map f A u F)
include s
theorem complement : IsCompl f.ker (ortho A f) := by
  have := RationalHodge.finite v
  let t := (test A f).comp f.ker.subtype
  have b : Injective t := LinearMap.ker_eq_bot.mp (bot_unique fun x h =>
    Subtype.ext (Submodule.disjoint_def.mp s.separates x.val x.prop h))
  have u := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).mp b
  refine ⟨s.separates,codisjoint_iff_le_sup.mpr (fun x _ => ?_)⟩
  obtain ⟨y,hy⟩ := u (test A f x)
  have g : x-y.val∈ortho A f := by
    rw [LinearMap.mem_ker,map_sub,show test A f y.val=test A f x from hy,sub_self]
  exact Submodule.mem_sup.mpr ⟨y.val,y.prop,x-y.val,g,by abel⟩

theorem reflects (p:ℤ) (x:V) (e:x∈ortho A f) (q:f x∈F p) : x∈G p := by
  obtain ⟨z,rfl⟩ := A.H.pure.onto x
  let j := MixedStrictness.level A.depth A.shift p
  have c : lower A z j∈ortho A f := by
    refine Submodule.sum_mem _ fun i _ => ?_
    split
    · exact Submodule.zero_mem _
    exact s.orthogonal z e i
  rw [←total A z j,Submodule.disjoint_def.mp s.separates _ (s.cut z p q) c,add_zero]
  exact up A z p
end Map

end SharpPeriods.DeligneOrthocomplement


end

/-! ## The orthogonal complement is defined over the rational lattice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthocomplement
open Hodge Hodge.Decomposition RationalHodge PureDegeneration Module
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {G:ℤ→Submodule ℂ V} {F:ℤ→Submodule ℂ U} (A:Polarized v k G) (f:V→ₗ[ℂ]U)
abbrev IntegralKernel := ↥(within L f.ker)
abbrev impose (y:IntegralKernel (L:=L) f) : Dual ℂ V := A.H.B.flip y.val.val
theorem equations (y:IntegralKernel (L:=L) f) : DeligneEquations.Allowed L (impose A f y) := by
  intro x hx
  obtain ⟨a,e⟩ := A.rational _ (RationalHodge.integral _ hx) _ (RationalHodge.integral _ y.prop)
  exact ⟨a,e.symm⟩

namespace Map
variable {f A} (s:Map f A u F)
include s
theorem criterion (x:V) : x∈ortho A f ↔ ∀i,impose A f i x=0 := by
  refine ⟨fun t i => (kills A f x).mp t _ i.val.prop,fun h => ?_⟩
  have t : ⊤≤(test A f x).ker := by
    rw [←(show Submodule.span ℂ (within L f.ker)=⊤ from DeligneEquations.rational v u f s.rational)]
    exact Submodule.span_le.mpr (fun y hy => h ⟨y,hy⟩)
  exact LinearMap.ext fun y => t (show y∈⊤ from Submodule.mem_top)

theorem rational_ortho : Rational L (ortho A f) :=
  DeligneEquations.kernel v _ (equations A f) _ s.criterion

theorem lifts {x:V} (h:x∈ortho A f) (t:f x∈fractions P) : x∈fractions L := by
  obtain ⟨y,hy,eqn,r⟩ := DeligneEquations.preimage v _ (equations A f) u f s.rational x t ((s.criterion x).mp h)
  have w : y-x=0 := Submodule.disjoint_def.mp s.separates _ (by rw [LinearMap.mem_ker,map_sub,eqn,sub_self])
    ((ortho A f).sub_mem ((s.criterion y).mpr r) h)
  exact sub_eq_zero.mp w ▸ hy
end Map

end SharpPeriods.DeligneOrthocomplement


end

/-! ## Integral polarization of the quotient by a Hodge substructure -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthocomplement
open Hodge Hodge.Decomposition RationalHodge PureDegeneration Module
open scoped ComplexOrder
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {G:ℤ→Submodule ℂ V} {F:ℤ→Submodule ℂ U} (A:Polarized v k G) (f:V→ₗ[ℂ]U)
namespace Map
variable {f A} (s:Map f A u F) (g:Surjective f)
include s g in
theorem bijective : Bijective (f.comp (ortho A f).subtype) := by
  refine ⟨LinearMap.ker_eq_bot.mp (bot_unique (fun x h => Subtype.ext
    (Submodule.disjoint_def.mp s.separates x.val h x.prop))),fun y => ?_⟩
  obtain ⟨x,rfl⟩ := g y
  obtain ⟨b,hb,c,hc,rfl⟩ := Submodule.mem_sup.mp (show x∈f.ker ⊔ ortho A f by rw [s.complement.sup_eq_top];exact Submodule.mem_top)
  refine ⟨⟨c,hc⟩,?_⟩
  rw [map_add,LinearMap.mem_ker.mp hb,zero_add];rfl

abbrev transfer := LinearEquiv.ofBijective (f.comp (ortho A f).subtype) (s.bijective g)
abbrev lift : U→ₗ[ℂ]V := (ortho A f).subtype.comp (s.transfer g).symm.toLinearMap
theorem inside (x) : s.lift g x∈ortho A f := ((s.transfer g).symm x).prop
theorem section_eq (x) : f (s.lift g x)=x := (s.transfer g).apply_symm_apply x

theorem embeds : DelignePolarizedSub.Embeds A (s.lift g) u F where
  pure := s.opposed
  injective := LeftInverse.injective (s.section_eq g)
  rational x h := s.lifts (s.inside g x) (by rw [s.section_eq];exact RationalHodge.integral _ h)
  filtered p x h := s.reflects p _ (s.inside g x) (by rw [s.section_eq];exact h)

theorem polarized : ∃(B:Polarized u k F) (n:ℕ),0<n ∧ B.depth=A.depth ∧ B.shift=A.shift ∧
    ∀x y,B.H.B x y=n • A.H.B (s.lift g x) (s.lift g y) := (s.embeds g).polarized
end Map

structure Claims : Prop where
  quotient : ∀{V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {P:Set U} {v:Full L} {u:Full P} {k:ℕ}
    {G:ℤ→Submodule ℂ V} {F:ℤ→Submodule ℂ U} (A:Polarized v k G) (f:V→ₗ[ℂ]U)
    (s:Map f A u F),IsCompl f.ker (ortho A f) ∧ Rational L (ortho A f) ∧
    ∀g:Surjective f,∃(B:Polarized u k F) (n:ℕ),0<n ∧ B.depth=A.depth ∧ B.shift=A.shift ∧
      ∀x y,B.H.B x y=n • A.H.B (s.lift g x) (s.lift g y)
theorem verified : Claims := ⟨fun _ _ s => ⟨s.complement,s.rational_ortho,s.polarized⟩⟩

end SharpPeriods.DeligneOrthocomplement
