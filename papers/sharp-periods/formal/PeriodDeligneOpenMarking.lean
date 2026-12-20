module

public import PeriodDeligneOpenPeriodRows

@[expose] public section

/-! # The fixed punctured curve and its moving markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenMarking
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
variable {U:Space} (E:Compactification U) [hu:T2Space (Point U)]
    (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (q:∀j x,L.mark j x=along (b j) x)

open CompactHodge (Isomorphism fiber exactL)
open DeligneRelativeCup (strip)
variable (h:Isomorphism L) (x:Point S)
omit [T2Space (Point U)]
abbrev absolute:=E.mixed (finite_empty: (∅:DeligneMarked.Mark U).Finite) 1
abbrev original := E.mixed (L.finite x) 1
def family : Structure (first P) := fun x => DeligneTransport.identify (fiber L h x).symm (original E L x)
  (DeligneTransport.back (fiber L h x) (exactL L h x))

def Intrinsic (M : Structure (first P)) :=
  ∀ x,(original E L x).Maps (M x) (RelativeBetti.pull 1 (L.fiber x))

theorem intrinsic : Intrinsic E L (family E L h) := by
  intro y
  let e := (fiber L h y).symm
  let a := DeligneTransport.back (fiber L h y) (exactL L h y)
  exact DeligneTransport.inverse e (family E L h y).full (RationalHodge.agrees_fractions e a) (original E L y)

theorem steps (M : Structure (first P)) (k : Intrinsic E L M) (p : ℤ) :
    ((original E L x).F p).map (fiber L h x).toLinearMap=(M x).F p ∧
    ((original E L x).W p).map (fiber L h x).toLinearMap=(M x).W p :=
  (k x).identifies (fiber L h x).surjective p

theorem independent (M : Structure (first P)) (k : Intrinsic E L M) : M=family E L h := by
  funext x
  refine DeligneGeometry.Mixed.independent ?_ ?_
  · exact fun i => ((steps E L h x _ k i).2.symm.trans (steps E L h x _ (intrinsic E L h) i).2).le
  exact fun i => ((steps E L h x _ k i).1.symm.trans (steps E L h x _ (intrinsic E L h) i).1).le

theorem effective : DeligneEffective.Effective (family E L h x) := by
  have j := E.effective (L.finite x) 1
  constructor
  · rw [←(steps E L h x _ (intrinsic E L h) (-1)).2,j.negative,Submodule.map_bot]
  rw [←(steps E L h x _ (intrinsic E L h) 0).1,j.zero,Submodule.map_top,LinearEquiv.range]


theorem weight_zero : (original E L x).W 0=(strip (L.marked x) 1).ker:=by
  exact (E.W (L.finite x) 0).trans (by simp)
include hu in
theorem bottom : (family E L h x).W 0=(L.shift x).range := by
  rw [←(steps E L h x _ (intrinsic E L h) 0).2,weight_zero,CompactMotion.Marking.shift,
    LinearMap.range_comp,L.label_range]
  rfl
theorem top : (family E L h x).W 2=⊤ := by
  have a:(original E L x).W 2=⊤:=(E.W (L.finite x) 2).trans (by simp)
  rw [←(steps E L h x _ (intrinsic E L h) 2).2,a,Submodule.map_top,LinearEquiv.range]
theorem limit : (family E L h x).F 2=⊥ := by
  have a:(original E L x).F 2=⊥:=rfl
  rw [←(steps E L h x _ (intrinsic E L h) 2).1,a,Submodule.map_bot]
theorem graded : DeligneGradedPolarization.All (family E L h x) :=
  DeligneFiniteModification.surject (intrinsic E L h x) (fiber L h x).surjective (E.graded (L.finite x) 1)

end SharpPeriods.DeligneOpenMarking


end

/-! ## Horizontal comparison with absolute cohomology -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenMarking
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
abbrev projection := (strip (L.marked x) 1).comp (fiber L h x).symm.toLinearMap
omit [T2Space (Point U)] in
theorem maps : (family E L h x).Maps (absolute E) (projection L h x) := by
  have a:=E.functorial finite_empty E (L.finite x) (𝟙 U) (mapsTo_empty _ _) 1
  have r : DeligneMarked.arrow (𝟙 U) (mapsTo_empty _ (L.marked x))=DeligneExceptional.enlarge (empty_subset (L.marked x)):=by
    apply Cycles.Transport.pair_ext;ext s;exact Category.comp_id s
  rw [r] at a
  exact DeligneTransport.comp (original E L x) (DeligneTransport.identifies _ _ _) a
theorem onto : Surjective (projection L h x) := (CompactMotion.onto (L.finite x)).comp (fiber L h x).symm.surjective

omit [T2Space (Point U)] in
theorem kernel : (family E L h x).W 0=(projection L h x).ker := by
  rw [←(steps E L h x _ (intrinsic E L h) 0).2,weight_zero,projection,
    LinearMap.ker_comp,Submodule.comap_equiv_eq_map_symm,LinearEquiv.symm_symm]

include E in
theorem kills (p : Fin n → ℂ) : projection L h x (L.shift x p)=0 :=
  (kernel E L h x).le ((bottom E L h x).ge ⟨p,rfl⟩)

theorem image_period {a : V (points U) 1} {f : Raw (points U) 1} (t : Reads f a) :
    projection L h x (L.period x f t.closed)=a := by
  let q := CompactMotion.points (L.finite x) t.closed
  change strip (L.marked x) 1 ((fiber L h x).symm (fiber L h x (CompactMotion.cls q)))=a
  rw [LinearEquiv.symm_apply_apply]
  exact RelativePotential.RepresentsForm.unique (CompactMotion.reads q).absolute t

variable {x} {y : Point S} (γ : Path x y)

include E in
theorem travels (v : MixedComparison.V (first P) x) :
    projection L h y (CompactRows.Move (first P) γ v)=projection L h x v := by
  obtain ⟨f,t⟩ := PureCup.exists_rep (projection L h x v)
  let m := L.period x f t.closed
  have k : v-m∈(projection L h x).ker := by
    change projection L h x (v-m)=0
    rw [map_sub,show projection L h x m=_ from image_period L h x t,sub_self]
  obtain ⟨p,hp⟩ := ((bottom E L h x).le ((kernel E L h x).ge k))
  have a : v=m+L.shift x p := by rw [hp];abel
  change projection L h y (CompactMotion.Marking.move γ P.stable v)=_
  conv_lhs => rw [a,map_add,CompactMotion.Marking.flat]
  rw [show m=L.period x f t.closed from rfl,L.integrated,map_add,map_sub,kills E,kills E,sub_zero,add_zero]
  exact image_period L h y t


end SharpPeriods.DeligneOpenMarking


end

/-! ## Every positive weight is read on the absolute quotient -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOpenMarking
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
theorem weight (k:ℤ) (a:0≤k) :
    (family E L h x).W k=((absolute E).W k).comap (projection L h x) := by
  rw [←((maps E L h x).identifies (onto L h x) k).2,Submodule.comap_map_eq,←kernel E,sup_eq_left.mpr ((family E L h x).up a)]

def Claims := ∀{S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
  {U:Space} (E:Compactification U) [T2Space (Point U)] (L:CompactMotion.Marking P.space (points U) n)
  (h:Isomorphism L) (x:Point S),DeligneGradedPolarization.All (family E L h x) ∧
    (family E L h x).W 0=(L.shift x).range ∧
    ∀k:ℤ,0≤k → (family E L h x).W k=((absolute E).W k).comap (projection L h x)
theorem verified:Claims:=fun E _ L h x => ⟨graded E L h x,bottom E L h x,weight E L h x⟩

end SharpPeriods.DeligneOpenMarking
