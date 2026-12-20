module

public import PeriodDeligneOpenMarking

@[expose] public section

/-! # Logarithmic generators regular on the compact curve in weight one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenGenerators
open Filter CategoryTheory AlgebraicGeometry PureCup
open GeometricPeriods (Pair)
open Schemes (Space Point along)
open DeligneCech (points)
open scoped Schemes Topology
open DeligneStrata (Structure)
open DeligneOpenPeriodRows (take motion)
open DeligneTracedMotion (Clean)
variable {S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
open CompactRows (first)
open PurePunctured (Compactification)
variable {U:Space} (E:Compactification U) [T2Space (Point U)]
    (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (q:∀j x,L.mark j x=along (b j) x)

open CompactHodge (Isomorphism fiber exactL)
open DeligneRelativeCup (strip)
variable (h:Isomorphism L) (x:Point S)

open DeligneOpenMarking (absolute family projection kernel weight maps onto intrinsic)
open PureLogarithm (Log)
open DeligneOpenPeriodRows (period Extends)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
omit [T2Space (Point U)]
variable {a:V (points U) 1}
theorem regular (r:a∈(absolute E).F 1) (t:a∈(absolute E).W 1) :
    ∃w:Raw (points E.X) 1,Reads (take E w) a ∧ PureDisk.Has E.atlas w := by
  have e:(absolute E).W 1=(PureMarks.res (X:=points E.X) E.Z).range.comap (E.q ∅):=
    (E.W finite_empty 1).trans (by simp)
  rw [e] at t
  obtain ⟨p,hp⟩:=t
  change a∈E.flag ∅ at r
  obtain ⟨v,hv,gv⟩:=r
  have j : p∈PureDisk.periods E.atlas := by
    change p∈PureOpen.one (PureDisk.periods E.atlas) 1
    rw [←E.open_curve.low 1]
    change PureMarks.res (X:=points E.X) E.Z p∈PureLogarithm.flag E.atlas E.Z
    rw [hp]
    exact ⟨v,hv.lower,gv⟩
  obtain ⟨w,t,k⟩:=j
  refine ⟨w,?_,k⟩
  have b:=PureGerms.read (X:=points E.X) (Y:=E.openSpace) (PureGerms.i (PureMarks.W (X:=points E.X) E.Z)) t
  have d:=PureGerms.read (X:=E.openSpace) (Y:=points U) E.points b
  change Reads (take E w) (E.transfer 1 (PureMarks.res (X:=points E.X) E.Z p)) at d
  rw [hp] at d
  change Reads _ (E.transfer 1 ((E.transfer 1).symm (strip (∅:Set (points U)) 1 a))) at d
  rw [LinearEquiv.apply_symm_apply] at d
  have u:strip (∅:Set (points U)) 1=LinearMap.id:=by
    unfold strip DelignePairWeights.pull
    rw [show DelignePairWeights.forget (∅:Set (points U))=𝟙 _ by apply Cycles.Transport.pair_ext;rfl,
      RelativeBetti.pull,CategoryTheory.Functor.map_id]
    rfl
  rw [u] at d;exact d
theorem choose (r:a∈(absolute E).F 1) :
    ∃w:Raw (points E.X) 1,Reads (take E w) a ∧ Log E.atlas E.Z w ∧ (a∈(absolute E).W 1 → Clean E.atlas E.Z w) := by
  by_cases s:a∈(absolute E).W 1
  · obtain ⟨w,p,t⟩:=regular E r s
    refine ⟨w,p,PureLogarithm.raw_ambient t,fun _ y=>?_⟩
    obtain ⟨a,h,j⟩:=t y
    exact PureLogarithm.local_zero h j
  change a∈E.flag ∅ at r
  obtain ⟨w,p,k⟩:=r
  exact ⟨w,p,k,fun t=>(s t).elim⟩

end SharpPeriods.DeligneOpenGenerators


end

/-! ## A single comparison reads all moving periods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenGenerators
open Filter CategoryTheory AlgebraicGeometry PureCup
open GeometricPeriods (Pair)
open Schemes (Space Point along)
open DeligneCech (points)
open scoped Schemes Topology
open DeligneStrata (Structure)
open DeligneOpenPeriodRows (take motion)
open DeligneTracedMotion (Clean)
variable {S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
open CompactRows (first)
open PurePunctured (Compactification)
variable {U:Space} (E:Compactification U) [T2Space (Point U)]
    (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (q:∀j x,L.mark j x=along (b j) x)

open CompactHodge (Isomorphism fiber exactL)
open DeligneRelativeCup (strip)
variable (h:Isomorphism L) (x:Point S)

open DeligneOpenMarking (absolute family projection kernel weight maps onto intrinsic)
open PureLogarithm (Log)
open DeligneOpenPeriodRows (period Extends)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
abbrev H (j:ℤ) := (absolute E).F 1⊓(absolute E).W j
abbrev step (j:ℤ) := (family E L h x).F 1⊓(family E L h x).W j
variable (j:ℤ) (t:H E j)
def form := (choose E t.prop.1).choose
omit [T2Space (Point U)] in
theorem reads : Reads (take E (form E j t)) t.val:=(choose E t.prop.1).choose_spec.1
omit [T2Space (Point U)] in
theorem log : Log E.atlas E.Z (form E j t) := (choose E t.prop.1).choose_spec.2.1
omit [T2Space (Point U)] in
theorem clean (a:j≤1):Clean E.atlas E.Z (form E j t) :=
    (choose E t.prop.1).choose_spec.2.2 ((absolute E).up a t.prop.2)
abbrev evaluate := period E L (form E j t) (reads E j t).closed
theorem lower : projection L h x (evaluate E L j t x)=t.val :=
  DeligneOpenMarking.image_period L h x (reads E j t)
theorem high : evaluate E L j t x∈(family E L h x).F 1 := by
  let q:=CompactMotion.points (L.finite x) (reads E j t).closed
  have p:CompactMotion.cls q∈(DeligneOpenMarking.original E L x).F 1:=
    ⟨form E j t,CompactMotion.reads q,log E j t⟩
  exact (intrinsic E L h x).hodge 1 p
theorem member (s:0≤j) : evaluate E L j t x∈step E L h x j := by
  refine ⟨high E L h x j t,?_⟩
  rw [weight E L h x j s]
  change projection L h x (evaluate E L j t x)∈(absolute E).W j
  rw [lower];exact t.prop.2
omit [T2Space (Point U)] in
theorem unique : Set.InjOn (projection L h x) ((family E L h x).F 1) := by
  intro a ha b hb e
  apply sub_eq_zero.mp
  have d:= (DeligneOpenMarking.effective E L h x).neutral _ false (show (0:ℤ)<1 by omega)
  apply d.le
  refine ⟨((family E L h x).F 1).sub_mem ha hb,?_⟩
  rw [kernel]
  change projection L h x (a-b)=0
  rw [map_sub,e,sub_self]
def linear : H E j→ₗ[ℂ]MixedComparison.V (first P) x where
  toFun a:=evaluate E L j a x
  map_add' a b:=by
    apply unique E L h x (high E L h x j _) (((family E L h x).F 1).add_mem (high E L h x j a) (high E L h x j b))
    rw [map_add,lower,lower,lower];rfl
  map_smul' c a:=by
    apply unique E L h x (high E L h x j _) (((family E L h x).F 1).smul_mem _ (high E L h x j a))
    rw [map_smul,lower,lower];rfl
theorem injective : Injective (linear E L h x j) := by
  intro a b e
  exact Subtype.ext ((lower E L h x j a).symm.trans ((congrArg (projection L h x) e).trans (lower E L h x j b)))
theorem generates (p:0≤j) : (linear E L h x j).range=step E L h x j := by
  refine le_antisymm ?_ fun a ha=>?_
  · rintro _ ⟨v,rfl⟩;exact member E L h x j v p
  let t:H E j:=⟨projection L h x a,(maps E L h x).hodge 1 ha.1,(maps E L h x).weight j ha.2⟩
  exact ⟨t,unique E L h x (high E L h x j t) ha.1 (lower E L h x j t)⟩

end SharpPeriods.DeligneOpenGenerators


end

/-! ## Uniform algebraic generators for the joint filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenGenerators
open Filter CategoryTheory AlgebraicGeometry PureCup
open GeometricPeriods (Pair)
open Schemes (Space Point along)
open DeligneCech (points)
open scoped Schemes Topology
open DeligneStrata (Structure)
open DeligneOpenPeriodRows (take motion)
open DeligneTracedMotion (Clean)
variable {S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
open CompactRows (first)
open PurePunctured (Compactification)
variable {U:Space} (E:Compactification U) [T2Space (Point U)]
    (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (q:∀j x,L.mark j x=along (b j) x)

open CompactHodge (Isomorphism fiber exactL)
open DeligneRelativeCup (strip)
variable (h:Isomorphism L) (x:Point S)

open DeligneOpenMarking (absolute family projection kernel weight maps onto intrinsic)
open PureLogarithm (Log)
open DeligneOpenPeriodRows (period Extends)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient
variable (j:ℤ)
abbrev size := Module.finrank ℂ (H E j)
def basis : Module.Basis (Fin (size E j)) ℂ (H E j) := by
  have:=RationalHodge.finite (absolute E).full
  exact Module.finBasis _ _
abbrev col (i:Fin (size E j)) := evaluate E L j (basis E j i)
include h in
theorem free : LinearIndependent ℂ (fun i => col E L j i x) :=
  (basis E j).linearIndependent.map' (linear E L h x j) (LinearMap.ker_eq_bot.mpr (injective E L h x j))
theorem span (s:0≤j) : DeligneStrata.F (family E L h) 1 ⊓ DeligneStrata.W (family E L h) j=RegularSections.span (col E L j) := by
  funext x
  change step E L h x j=Submodule.span ℂ (range (linear E L h x j ∘ basis E j))
  rw [range_comp,←Submodule.map_span,(basis E j).span_eq,Submodule.map_top,generates _ _ _ _ _ s]
theorem high_span : DeligneStrata.F (family E L h) 1=RegularSections.span (col E L 2) := by
  rw [←span E L h 2 (by decide),show DeligneStrata.W (family E L h) 2=⊤ from funext (DeligneOpenMarking.top E L h),
      inf_top_eq]
include q in
theorem extends' (i:Fin (size E j)) : Extends (motion E L b) (col E L j i) (j≤1) := by
  intro d D
  let v:=basis E j i
  have w:=DeligneOpenPeriodRows.regular E L b q (form E j v) (reads E j v).closed (log E j v) d D
  refine ⟨w.1,fun c u=>?_⟩
  obtain ⟨r,k,p,y⟩:=w.2 c u
  exact ⟨r,k,p,fun a=>y (clean E j v a)⟩

def Claims:=∀{S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
  {U:Space} (E:Compactification U) [T2Space (Point U)] (L:CompactMotion.Marking P.space (points U) n)
  (b:Fin n→(S⟶U)) (_:∀j x,L.mark j x=along (b j) x) (h:Isomorphism L) (j:ℤ),0≤j →
    DeligneStrata.F (family E L h) 1⊓DeligneStrata.W (family E L h) j=RegularSections.span (col E L j) ∧
    (∀x,LinearIndependent ℂ (fun i => col E L j i x)) ∧ (∀i,Extends (motion E L b) (col E L j i) (j≤1))
theorem verified:Claims:=fun E _ L b q h j a=>⟨span E L h j a,fun x => free E L h x j,extends' E L b q j⟩

end SharpPeriods.DeligneOpenGenerators
