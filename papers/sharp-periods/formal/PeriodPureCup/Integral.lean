module

public import PeriodPureCup.Conjugation
public import PeriodRelativeBetti.Integral
public import PeriodRelativeBetti.IntegralChains

@[expose] public section

/-! # Integral singular representatives and the lattice of cup products -/

noncomputable section

open Set CategoryTheory
open scoped Topology Classical
namespace SharpPeriods.PureCup
open Cycles.Chains Cycles.Transport RelativeBetti
variable {X : TopCat.{0}} {n : ℕ}

open Kronecker

def liftInt (v : Cocycles (Scalar.short ℤ (P X) n)) : Cocycles (Scalar.short ℂ (P X) n) := by
  let u := Scalar.Extension.lift (Scalar.degree ℂ (P X) n)
    ((Int.castAddHom ℂ).comp v.val.toAddMonoidHom)
  refine ⟨u,?_⟩
  change u.comp ((Scalar.chain ℂ (P X)).d _ n).hom = 0
  refine Scalar.Extension.ext (Scalar.degree ℂ (P X) _) fun x => ?_
  change u ((Scalar.chain ℂ (P X)).d _ n (Scalar.onChains ℂ (P X) _ x)) = 0
  erw [←Scalar.inc_d,Scalar.Extension.lift_apply]
  change (v.val ((Scalar.short ℤ (P X) n).f x) : ℂ)=0
  exact (congrArg (fun a:ℤ => (a:ℂ)) (Kronecker.vanish _ v x)).trans Int.cast_zero

theorem liftInt_eq (v : Cocycles (Scalar.short ℤ (P X) n)) :
    DeligneRational.functional ∅ n (liftInt v)=includeClass (P X) n (cls _ v) := by
  apply RelativeBetti.ext _ _ RelativeBetti.C
  intro z
  obtain ⟨w,rfl⟩ := onto (Scalar.short ℤ (P X) n) z
  erw [include_eval,Scalar.inc_cls]
  exact (Kronecker.eval _ (liftInt v) (Scalar.liftCycle ℂ (P X) n w)).trans
    ((Scalar.Extension.lift_apply _ _ _).trans (congrArg (fun a:ℤ => (a:ℂ)) (Kronecker.eval _ v w).symm))

def Integral (f : Raw X n) := ∀σ, ∃m:ℤ, (m:ℂ)=f σ

theorem liftInt_integral (v : Cocycles (Scalar.short ℤ (P X) n)) :
    Integral (scalar (liftInt v)) := by
  intro σ
  unfold scalar rel
  rw [LinearMap.comp_apply,encode_atom]
  let w := Relative.generator (singularPair (P X)) ℤ n ((simplexEquiv X n).symm σ) (1:ℤ)
  use v.val w
  change _=(liftInt v).val (Relative.generator (singularPair (P X)) ℂ n ((simplexEquiv X n).symm σ) (1:ℂ))
  erw [←Scalar.singular_generator ℂ n (P X)]
  exact (Scalar.Extension.lift_apply (Scalar.degree ℂ (P X) n) ((Int.castAddHom ℂ).comp v.val.toAddMonoidHom) w).symm

theorem exists_integral {x:V X n} (hx:x∈lattice (P X) n) : ∃f,Reads f x ∧ Integral f := by
  rw [←image_lattice] at hx
  obtain ⟨z,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := onto (dual (Scalar.short ℤ (P X) n)) z
  erw [←liftInt_eq v]
  exact ⟨_,evaluation _,liftInt_integral _⟩
abbrev K (X : TopCat.{0}) := singularPair (P X)

theorem integer_chain (w : (Scalar.chain ℤ (P X)).X n) :
    ∃ c : IntegralChains.Chain X n, rel ∅ n (IntegralChains.scalar c)=Scalar.onChains ℂ (P X) n w := by
  let i : Relative.outside (K X) n → Simp X n := fun σ => simplexEquiv X n σ.val
  let B := Scalar.onChains ℂ (P X) n
  have e : ((rel (∅:Set X) n).restrictScalars ℤ).comp (IntegralChains.scalar.comp (IntegralChains.push i)) =
      (B.comp (Relative.encode (K X) ℤ n).toAddMonoidHom).toIntLinearMap := by
    apply IntegralChains.ext_atoms
    intro σ
    change rel ∅ n (IntegralChains.scalar (IntegralChains.push i (IntegralChains.atom σ))) =
      Scalar.onChains ℂ (P X) n (Relative.encode (K X) ℤ n (Finsupp.single σ 1))
    rw [IntegralChains.push_atom,IntegralChains.atom_eq,Relative.encoded]
    unfold rel
    rw [LinearMap.comp_apply,encode_atom]
    change Relative.generator (K X) ℂ n ((simplexEquiv X n).symm (i σ)) (1:ℂ)=_
    rw [show (simplexEquiv X n).symm (i σ)=σ.val from (simplexEquiv X n).symm_apply_apply _]
    exact (Scalar.singular_generator ℂ n (P X) σ.val).symm
  let v := Relative.retract (K X) ℤ n w
  exact ⟨IntegralChains.push i v,(DFunLike.congr_fun e v).trans (congrArg B (Relative.right _ _ _ w))⟩

theorem integral_representative (z : HZ (P X) n) :
    ∃ c : IntegralChains.Chain X n, Represents ∅ n (IntegralChains.scalar c) (inc (P X) n z) := by
  obtain ⟨w,rfl⟩ := onto (Scalar.short ℤ (P X) n) z
  obtain ⟨c,hc⟩ := integer_chain w.val
  let T := Scalar.short ℂ (P X) n
  let v := Scalar.liftCycle ℂ (P X) n w
  refine ⟨c,?_⟩
  change T.pOpcycles (rel ∅ n (IntegralChains.scalar c))=T.homologyι (Scalar.inc ℂ (P X) n (cls _ w))
  rw [hc,Scalar.inc_cls]
  change T.pOpcycles v.val=T.homologyι (cls T v)
  rw [Kronecker.cls_eq]
  exact ((ConcreteCategory.congr_hom T.homology_π_ι (T.moduleCatCyclesIso.inv v)).trans
    (congrArg T.pOpcycles (ConcreteCategory.congr_hom T.moduleCatCyclesIso_inv_iCycles v))).symm

theorem lattice_iff (x : V X n) : x∈lattice (P X) n ↔ ∃f,Reads f x ∧ Integral f := by
  refine ⟨exists_integral,?_⟩
  rintro ⟨f,h,g⟩ z
  obtain ⟨c,hc⟩ := integral_representative z
  choose m hm using g
  let a := Finsupp.linearCombination ℤ m
  have e : (Int.castAddHom ℂ).toIntLinearMap.comp a = ((extend f).restrictScalars ℤ).comp IntegralChains.scalar := by
    apply IntegralChains.ext_atoms
    intro i
    change ((a (Finsupp.single i 1)):ℂ) = extend f (IntegralChains.scalar (IntegralChains.atom i))
    rw [IntegralChains.atom_eq,extend_atom,show a (Finsupp.single i 1)=m i by simp [a],hm]
  exact ⟨a c,(DFunLike.congr_fun e c).trans (h _ _ hc)⟩

theorem integral {x y : V X 1} (hx:x∈lattice (P X) 1) (hy:y∈lattice (P X) 1) : cup X x y∈lattice (P X) 2 := by
  obtain ⟨f,hf,ef⟩ := exists_integral hx
  obtain ⟨g,hg,eg⟩ := exists_integral hy
  refine (lattice_iff _).mpr ⟨_,reads hf hg,fun σ => ?_⟩
  obtain ⟨a,ha⟩ := ef (face σ 2)
  obtain ⟨b,hb⟩ := eg (face σ 0)
  exact ⟨a*b,by rw [prod_eq,Int.cast_mul,ha,hb]⟩

end SharpPeriods.PureCup
