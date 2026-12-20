module

public import PeriodDeligneProfiles
public import PeriodDeligneMarkedMotion

@[expose] public section

/-! # Degree-zero cohomology detects path components -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedFiber
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open DeligneGeometry
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y}

open Cycles.Chains
def spot (x:X) := (IsCycle.represents (A:=∅) (c:=atom (.const (Delta 0) x)) True.intro).choose
theorem separates (x y:X) (p:¬Joined x y) (a b:ℂ) :
    ∃v:PureCup.V X 0,v (spot x)=a ∧ v (spot y)=b := by
  let f := fun z:X => if Joined x z then a else b
  let g:PureCup.Raw X 0 := fun t => f (t default)
  have c {z w:X} (h:Joined z w) : f z=f w := by
    have r : Joined x z ↔ Joined x w := ⟨fun k => k.trans h,fun k => k.trans h.symm⟩
    simp only [f,r]
  have k : PureCup.diff g=0 := by
    funext σ
    rw [PureCup.two]
    exact sub_eq_zero.mpr (c ((PathConnectedSpace.joined (front 0 default) (front 1 default)).map σ.continuous))
  obtain ⟨v,hv⟩ := PureCup.exists_class k
  have t (z:X) : v (spot z)=f z := by
    have r := (IsCycle.represents (A:=∅) (c:=atom (.const (Delta 0) z)) True.intro).choose_spec
    erw [←hv _ _ r,extend_atom]
    rfl
  exact ⟨v,(t x).trans (ite_eq_left (Joined.refl x)),(t y).trans (ite_eq_right p)⟩

theorem joined [FiniteDimensional ℂ (PureCup.V X 0)] (p:Module.finrank ℂ (PureCup.V X 0)≤1) (x y:X) : Joined x y := by
  by_contra a
  let f:PureCup.V X 0→ₗ[ℂ](ℂ × ℂ) := (LinearMap.applyₗ (spot x)).prod (LinearMap.applyₗ (spot y))
  have c : Surjective f := by
    rintro ⟨b,d⟩
    obtain ⟨v,t,u⟩ := separates x y a b d
    exact ⟨v,Prod.ext t u⟩
  have b := (LinearMap.finrank_le_finrank_of_surjective c).trans p
  rw [Module.finrank_prod,Module.finrank_self] at b
  omega

end SharpPeriods.DeligneMarkedFiber


end

/-! ## The geometric properties of marked projective fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedFiber
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open DeligneGeometry
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y}

abbrev At (U:Set X) (k:ℕ) := Mixed (RelativeBetti.lattice (pair U) k)
structure First (M:At U 1) : Prop where
  finite : U.Finite
  joined : Connected U
  kernel : M.W 0=K U
  cup : DeligneCupLine.Polar M
  second : Module.finrank ℂ (V U 2)≤1
abbrev TopLayer {k} (M:At U k) := Layer (RelativeBetti.lattice (pair U) k) (M.prev k) (M.W k) M.F k
structure Other {k} (M:At U k) : Prop where
  kernel : M.prev k=⊥
  layer : Nonempty (TopLayer M)
  rank : Module.finrank ℂ (V U k)≤1

open DeligneProfiles
variable (Z:Schemes.Space) [DeligneTerms.Pure Z] {A:DeligneMarked.Mark Z} (a:Profile Z) (t:A.Finite)
include a in
theorem first : First (X:=Top Z) (U:=A) (DeligneMarked.mixed t 1) := by
  have : FiniteDimensional ℂ (Betti Z 0) := RationalHodge.finite (DelignePureAbsolute.absolute Z 0).full
  exact ⟨t,fun u v => joined (a.rank 0 (by decide)) u.val v.val,kernel Z t 1,marked Z t a,rank Z t a 2 (by decide)⟩

include a in
theorem topLayer (k:ℕ) : Nonempty (TopLayer (X:=Top Z) (U:=A) (DeligneMarked.mixed t k)) := by
  let M := DeligneMarked.mixed t k
  let C := (DelignePureAbsolute.ordinary Z a.polar k).some
  have b := maps Z t k
  have d := kernel Z t k
  obtain ⟨B,_⟩ := DeligneGradedPolarization.inherits M C (strip (X:=Top Z) A k) d.le
    (inf_le_right.trans d.ge) b.rational (fun n => inf_le_left.trans (b.hodge n))
  exact ⟨DeligneLayers.layer B (DeligneLayers.vanishes M (DeligneExceptional.marked_effective t k) k)⟩
include a in
theorem other (k:ℕ) (hk:k≠1) : Other (X:=Top Z) (U:=A) (DeligneMarked.mixed t k) :=
  ⟨(kernel Z t k).trans (LinearMap.ker_eq_bot.mpr (DeligneProfiles.injective Z t k hk)),topLayer Z a t k,rank Z t a k hk⟩
end SharpPeriods.DeligneMarkedFiber


end

/-! ## Invariance under isomorphisms of pairs preserving the intrinsic flags -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedFiber
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open DeligneGeometry
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y}

open DeligneCupLine (pull)
open DeligneMarkedMotion (induced induces)
open Cycles.Chains (underlying)
variable (f:pair T≅pair U)
theorem back (x:T) : induced f.inv (induced f.hom x)=x :=
  congrArg (fun a:pair T⟶pair T => induced a x) f.hom_inv_id
def points : T≃U := ⟨induced f.hom,induced f.inv,back f,back f.symm⟩
include f in
theorem connected (c:Connected U) : Connected T := by
  intro x y
  have r := (c (induced f.hom x) (induced f.hom y)).map (underlying f.inv).continuous
  rwa [←induces,←induces,back,back] at r
theorem restrict (a:pair T⟶pair U) (x:K U) : RelativeBetti.pull 1 a x.val∈K T := by
  obtain ⟨g,h,t⟩ := representative U x
  rw [←t,natural]
  exact DeligneEndpoints.mem ..
theorem agrees : RationalHodge.Agrees (pull f 1) (K U) (K T) := by
  intro z
  constructor
  · intro h
    have a := restrict f.inv ⟨pull f 1 z,h⟩
    change (pull f 1).symm (pull f 1 z)∈K U at a
    rwa [LinearEquiv.symm_apply_apply] at a
  intro h
  exact restrict f.hom ⟨z,h⟩

theorem First.push {M:At U 1} {N:At T 1} (p:M.Maps N (pull f 1).toLinearMap) (r:First M) : First N := by
  have : Finite U := r.finite.to_subtype
  have : Finite T := Finite.of_injective (points f) (points f).injective
  refine ⟨Set.toFinite T,connected f r.joined,?_,DeligneCupLine.identifies f M N p r.cup,?_⟩
  · ext v
    obtain ⟨w,rfl⟩ := (pull f 1).surjective v
    have a := (DeligneTransport.reflects _ (pull f 1).injective p 0).1
    rw [r.kernel] at a
    exact (SetLike.ext_iff.mp a w).trans (agrees f w).symm
  exact (pull f 2).finrank_eq.ge.trans r.second

theorem Other.push {k} {M:At U k} {N:At T k} (p:M.Maps N (pull f k).toLinearMap) (r:Other M) : Other N := by
  let g := pull f k
  have a (i) := DeligneTransport.reflects _ g.injective p i
  have u (i) : RationalHodge.Agrees g (M.W i) (N.W i) := fun x => SetLike.ext_iff.mp (a i).1 x
  have v (i) : RationalHodge.Agrees g (M.F i) (N.F i) := fun x => SetLike.ext_iff.mp (a i).2 x
  refine ⟨?_,⟨r.layer.some.push g (u (k-1)) (u k) v (DeligneStrata.agrees f k)⟩,g.finrank_eq.ge.trans r.rank⟩
  apply bot_unique
  intro x h
  obtain ⟨w,rfl⟩ := g.surjective x
  have b : w∈M.prev k := (u _ w).mp h
  rw [r.kernel] at b
  exact (congrArg g b).trans (map_zero g)

end SharpPeriods.DeligneMarkedFiber


end

/-! ## The system and automatic boundary conditions in a single weight -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedFiber
open CategoryTheory DeligneEndpoints DeligneRelativeCup DeligneLayers DeligneEndpointsForm
open Cycles.Transport (pair)
open DeligneCupLine (MixedAt)
open DeligneGeometry
variable {X Y:TopCat.{0}} {U:Set X} {T:Set Y}

open AlgebraicGeometry Schemes DeligneStrata
open scoped Schemes
variable {S:Space} [Smooth S.hom] (P:GeometricPeriods.Pair S)
theorem marked (M:Structure (DeligneCupLine.one P)) (h:Variation M)
    (s:∀x,First (U:=marks P x) (M x)) (a:IsCoveringMap (DeligneMarkedMotion.toBase P)) :
    DeligneSystems.Realized M 0 2 :=
  DeligneMarkedMotion.system P h ⟨fun x => (s x).kernel,fun x => (s x).joined,fun x => (s x).finite⟩
    (fun x => ⟨(s x).cup,(s x).second⟩) a

theorem single (M:Structure P) (h:Variation M) (u:∀x,Other (k:=P.degree) (U:=marks P x) (M x)) :
    DeligneSystems.Admissible M P.degree 1 := by
  let d := P.degree
  have a : DeligneSystems.Span M d 1 := by
    constructor
    · intro x
      erw [DeligneSystems.index,Int.natCast_zero,add_zero]
      exact (u x).kernel
    intro x
    erw [DeligneSystems.index,Int.natCast_one,add_sub_cancel_right]
    exact h.top x
  have b (x) (j:Fin 1) : Nonempty (DeligneSystems.At M d 1 x j) := by
    unfold DeligneSystems.At
    rw [DeligneSystems.lower,DeligneSystems.upper,show DeligneSystems.depth d 1 j=d by unfold DeligneSystems.depth;omega]
    exact (u x).layer
  let B := fun x j => (b x j).some
  have r : DeligneProportional.Dimensions M d 1 := by
    intro x j
    have : FiniteDimensional ℂ (MixedComparison.V P x) := MixedFlags.finite P x
    left
    exact (Submodule.finrank_quotient_le (RationalHodge.low (DeligneSystems.lo M d 1 x j) (DeligneSystems.hi M d 1 x j))).trans
      ((Submodule.finrank_le _).trans (u x).rank)
  exact DeligneSystems.one (DeligneProportional.realizes h B a (DeligneProportional.low_rank h B r))

structure Claims : Prop where
  fiber : ∀(Z:Space) [DeligneTerms.Pure Z] {A:DeligneMarked.Mark Z} (t:A.Finite),
    DeligneProfiles.Profile Z → First (X:=DeligneProfiles.Top Z) (U:=A) (DeligneMarked.mixed t 1) ∧
    ∀k≠1,Other (X:=DeligneProfiles.Top Z) (U:=A) (DeligneMarked.mixed t k)
  mixed : ∀{S:Space} [Smooth S.hom] (P:GeometricPeriods.Pair S) (M:Structure (DeligneCupLine.one P)),
    Variation M → (∀x,First (U:=marks P x) (M x)) → IsCoveringMap (DeligneMarkedMotion.toBase P) → DeligneSystems.Realized M 0 2
  pure : ∀{S:Space} [Smooth S.hom] (P:GeometricPeriods.Pair S) (M:Structure P),Variation M →
    (∀x,Other (k:=P.degree) (U:=marks P x) (M x)) → DeligneSystems.Admissible M P.degree 1
theorem verified : Claims := ⟨fun x _ _ t a => ⟨first x a t,other x a t⟩,@marked,@single⟩

end SharpPeriods.DeligneMarkedFiber
