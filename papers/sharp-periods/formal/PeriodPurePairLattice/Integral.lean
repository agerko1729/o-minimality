module

public import PeriodPureIndex
public import PeriodPurePunctured

@[expose] public section

/-! # Integral representatives in relative singular cohomology -/

noncomputable section
open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PurePairLattice
open Cycles.Chains Cycles.Transport RelativeBetti
open DeligneRelativeCup (V Reads strip)
open PureCup (Raw Integral)
open Kronecker
variable {X : TopCat.{0}} {n : ℕ} (U:Set X)

def cochain (f : Cocycles (DeligneRational.S U n)) : Raw X n :=
  fun σ => f.val (rel U n (atom σ))

theorem evaluation (f : Cocycles (DeligneRational.S U n)) :
    Reads (cochain U f) (DeligneRational.functional U n f) := by
  have e : extend (cochain U f) = f.val.comp (rel U n) := ext_atoms fun σ => extend_atom _ σ
  intro c y h
  rw [e]
  exact (DeligneRational.evaluation U n f h).symm


def liftInt (v : Cocycles (Scalar.short ℤ (pair U) n)) : Cocycles (Scalar.short ℂ (pair U) n) := by
  let u := Scalar.Extension.lift (Scalar.degree ℂ (pair U) n)
    ((Int.castAddHom ℂ).comp v.val.toAddMonoidHom)
  refine ⟨u,?_⟩
  change u.comp ((Scalar.chain ℂ (pair U)).d _ n).hom = 0
  refine Scalar.Extension.ext (Scalar.degree ℂ (pair U) _) fun x => ?_
  change u ((Scalar.chain ℂ (pair U)).d _ n (Scalar.onChains ℂ (pair U) _ x)) = 0
  erw [←Scalar.inc_d,Scalar.Extension.lift_apply]
  change (v.val ((Scalar.short ℤ (pair U) n).f x) : ℂ)=0
  exact (congrArg (fun a:ℤ => (a:ℂ)) (Kronecker.vanish _ v x)).trans Int.cast_zero

theorem liftInt_eq (v : Cocycles (Scalar.short ℤ (pair U) n)) :
    DeligneRational.functional U n (liftInt U v)=includeClass (pair U) n (cls _ v) := by
  apply RelativeBetti.ext _ _ RelativeBetti.C
  intro z
  obtain ⟨w,rfl⟩ := onto (Scalar.short ℤ (pair U) n) z
  erw [include_eval,Scalar.inc_cls]
  exact (Kronecker.eval _ (liftInt U v) (Scalar.liftCycle ℂ (pair U) n w)).trans
    ((Scalar.Extension.lift_apply _ _ _).trans (congrArg (fun a:ℤ => (a:ℂ)) (Kronecker.eval _ v w).symm))



theorem liftInt_integral (v : Cocycles (Scalar.short ℤ (pair U) n)) :
    Integral (cochain U (liftInt U v)) := by
  intro σ
  unfold cochain rel
  rw [LinearMap.comp_apply,encode_atom]
  let w := Relative.generator (singularPair (pair U)) ℤ n ((simplexEquiv X n).symm σ) (1:ℤ)
  use v.val w
  change _=(liftInt U v).val (Relative.generator (singularPair (pair U)) ℂ n ((simplexEquiv X n).symm σ) (1:ℂ))
  erw [←Scalar.singular_generator ℂ n (pair U)]
  exact (Scalar.Extension.lift_apply (Scalar.degree ℂ (pair U) n) ((Int.castAddHom ℂ).comp v.val.toAddMonoidHom) w).symm

theorem exists_integral {x:V U n} (hx:x∈lattice (pair U) n) : ∃f,Reads f x ∧ Integral f := by
  rw [←image_lattice] at hx
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := onto (dual (Scalar.short ℤ (pair U) n)) z
  erw [←liftInt_eq U v]
  exact ⟨_,evaluation U _,liftInt_integral U _⟩
abbrev K := singularPair (pair U)

theorem integer_chain (w : (Scalar.chain ℤ (pair U)).X n) :
    ∃ c : IntegralChains.Chain X n, rel U n (IntegralChains.scalar c)=Scalar.onChains ℂ (pair U) n w := by
  let i : Relative.outside (K U) n → Simp X n := fun σ => simplexEquiv X n σ.val
  let B := Scalar.onChains ℂ (pair U) n
  have e : ((rel U n).restrictScalars ℤ).comp (IntegralChains.scalar.comp (IntegralChains.push i)) =
      (B.comp (Relative.encode (K U) ℤ n).toAddMonoidHom).toIntLinearMap := by
    apply IntegralChains.ext_atoms
    intro σ
    change rel U n (IntegralChains.scalar (IntegralChains.push i (IntegralChains.atom σ))) =
      Scalar.onChains ℂ (pair U) n (Relative.encode (K U) ℤ n (Finsupp.single σ 1))
    rw [IntegralChains.push_atom,IntegralChains.atom_eq,Relative.encoded]
    unfold rel
    rw [LinearMap.comp_apply,encode_atom]
    change Relative.generator (K U) ℂ n ((simplexEquiv X n).symm (i σ)) (1:ℂ)=_
    rw [show (simplexEquiv X n).symm (i σ)=σ.val from (simplexEquiv X n).symm_apply_apply _]
    exact (Scalar.singular_generator ℂ n (pair U) σ.val).symm
  let v := Relative.retract (K U) ℤ n w
  exact ⟨IntegralChains.push i v,(DFunLike.congr_fun e v).trans (congrArg B (Relative.right _ _ _ w))⟩

theorem integral_representative (z : HZ (pair U) n) :
    ∃ c : IntegralChains.Chain X n, Represents U n (IntegralChains.scalar c) (inc (pair U) n z) := by
  obtain ⟨w,rfl⟩ := onto (Scalar.short ℤ (pair U) n) z
  obtain ⟨c,hc⟩ := integer_chain U w.val
  let T := Scalar.short ℂ (pair U) n
  let v := Scalar.liftCycle ℂ (pair U) n w
  refine ⟨c,?_⟩
  change T.pOpcycles (rel U n (IntegralChains.scalar c))=T.homologyι (Scalar.inc ℂ (pair U) n (cls _ w))
  rw [hc,Scalar.inc_cls]
  change T.pOpcycles v.val=T.homologyι (cls T v)
  rw [Kronecker.cls_eq]
  exact ((ConcreteCategory.congr_hom T.homology_π_ι (T.moduleCatCyclesIso.inv v)).trans
    (congrArg T.pOpcycles (ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles v))).symm

theorem lattice_iff (x : V U n) : x∈lattice (pair U) n ↔ ∃f,Reads f x ∧ Integral f := by
  refine ⟨exists_integral U,?_⟩
  rintro ⟨f,h,g⟩ z
  obtain ⟨c,hc⟩ := integral_representative U z
  choose m hm using g
  let a := Finsupp.linearCombination ℤ m
  have e : (Int.castAddHom ℂ).toIntLinearMap.comp a = ((extend f).restrictScalars ℤ).comp IntegralChains.scalar := by
    apply IntegralChains.ext_atoms
    intro i
    change ((a (Finsupp.single i 1)):ℂ) = extend f (IntegralChains.scalar (IntegralChains.atom i))
    rw [IntegralChains.atom_eq,extend_atom,show a (Finsupp.single i 1)=m i by simp [a],hm]
  exact ⟨a c,(DFunLike.congr_fun e c).trans (h _ _ hc)⟩

end SharpPeriods.PurePairLattice
end

noncomputable section
open Set Function CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PurePairLattice
open Cycles.Chains Cycles.Transport RelativeBetti
open DeligneRelativeCup (V Reads strip)
open PureCup (Raw Integral)
open Kronecker
variable {X : TopCat.{0}} {n : ℕ} (U:Set X)

theorem vanishes [DiscreteTopology U]{f:Raw X 1}(c:PureCup.diff f=0):DeligneRelativeCup.Vanishes U f:=by
  intro σ s
  let x:=σ (.single 0)
  let t:C(Delta 1,U):=⟨fun i=>⟨σ i,s i⟩,σ.continuous.subtype_mk _⟩
  have k (i):σ i=x:=congrArg Subtype.val (PreconnectedSpace.constant inferInstance t.continuous)
  let τ:Simp X 2:=ContinuousMap.const _ x
  have l (i):face τ i=σ:=ContinuousMap.ext fun z=>(k z).symm
  have h:=congrFun c τ
  rw [PureCup.three,l,l,l,Pi.zero_apply,sub_self,zero_add] at h
  exact h

theorem project [DiscreteTopology U]:
    strip U 1 '' lattice (pair U) 1 = lattice (PureCup.P X) 1:=by
  ext x
  constructor
  · rintro ⟨v,h,rfl⟩;exact integral_pull _ _ h
  intro h
  obtain ⟨f,k,u⟩:=PureCup.exists_integral h
  obtain ⟨v,l⟩:=DeligneRelativeCup.exists_class f k.closed (vanishes U k.closed)
  exact ⟨v,(lattice_iff U v).mpr ⟨f,l,u⟩,PureCup.unique l.absolute k⟩

open PureMarks (Space)
open PureRelative (projection)

theorem onto [DiscreteTopology U]{Y:TopCat.{0}}{M:Finset Y}(e:X≃ₜSpace M):
    projection U e '' lattice (pair U) 1=lattice (PureCup.P (Space M)) 1:=by
  apply Set.Subset.antisymm
  · rintro _ ⟨v,h,rfl⟩;exact PureRelative.integral U e h
  intro x hx
  have y:PureRelative.equiv e x∈lattice (PureCup.P X) 1:=(PureComplement.integral (U:=X) (T:=Space M) e 1 x).mpr hx
  rw [←project U] at y
  obtain ⟨v,r,k⟩:=y
  refine ⟨v,r,?_⟩
  change (PureRelative.equiv e).symm (strip U 1 v)=_
  rw [k,LinearEquiv.symm_apply_apply]

end SharpPeriods.PurePairLattice
