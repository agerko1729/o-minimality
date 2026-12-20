module

public import PeriodAlgebraicBundleOrdinary
public import PeriodConnecting.Lifts
public import Mathlib.RingTheory.AdicCompletion.Exactness

@[expose] public section

/-! # Exactness of the completed sequence of relative forms -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleWitness
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
namespace Form
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (I : Ideal R)
theorem lift (f : M →ₗ[R] N) {j x u} (h : Adic.Lifts I j x u) :
    Adic.Lifts I j (AdicCompletion.map I f x) (f u) :=
  congrArg (LinearMap.reduceModIdeal (I^j) f) h
theorem exact [IsNoetherianRing R] [Module.Finite R N] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (he : g.ker=f.range) (hg : Surjective g) {v} (h : AdicCompletion.map I g v=0) :
    ∃ w,AdicCompletion.map I f w=v := by
  have hf : Surjective f.rangeRestrict := by rintro ⟨_,x,rfl⟩;exact ⟨x,rfl⟩
  have hp : Function.Exact f.range.subtype g :=
    LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype,he])
  obtain ⟨u,hu⟩ := ((AdicCompletion.map_exact (I:=I) f.range.subtype_injective hp hg) v).mp h
  obtain ⟨w,rfl⟩ := AdicCompletion.map_surjective I hf u
  rw [AdicCompletion.map_comp_apply] at hu
  exact ⟨w,hu⟩
variable [Algebra ℂ R] [Algebra K R] [IsScalarTower ℂ K R]
open AlgebraicBundleRelative
theorem ker (j) : (forget K R j).ker = ideal R D j := by
  apply le_antisymm
  · intro v hv
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change strip R D j v = 0
    rw [← restore,show forget K R j v=0 from hv,map_zero]
  cases j with
  | zero => exact bot_le
  | succ j =>
    rintro _ ⟨u,rfl⟩
    change forget K R (j+1) (∑i,wedge ℂ (t R D i) j (u i))=0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [forget_wedge,wedge_base,LinearMap.zero_apply]
variable [Algebra.Smooth ℂ R]
include D in
theorem zero {v} (h : AdicCompletion.map I (forget K R 0) v=0) : v=0 := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have := AlgebraicBundleCut.finite ℂ R 0
  obtain ⟨w,hw⟩ := exact I (0 : Module.End R (Omega ℂ R 0)) (forget K R 0)
    (by rw [ker D,LinearMap.range_zero];rfl) (onto K R 0) h
  exact hw.symm.trans (by simp)
omit [Algebra.Smooth ℂ R] in
theorem wedge_map (a : R) (j) (v : Completed ℂ I j) :
    AdicCompletion.map I (wedge ℂ a j) v=FormalConnection.insertD ℂ I a j v :=
  Adic.ext fun l => ⟨_,lift I _ (Adic.lifts I l v),FormalConnection.insert_reads a (Adic.lifts I l v)⟩
abbrev proj (j : ℕ) (i : Fin n) : (Fin n → Omega ℂ R j) →ₗ[R] Omega ℂ R j := LinearMap.proj i
omit [Algebra.Smooth ℂ R] [IsScalarTower ℂ K R] in
theorem split (j) (v : AdicCompletion I (Fin n → Omega ℂ R j)) :
    AdicCompletion.map I (horizontal R D j) v =
      ∑i, FormalConnection.insertD ℂ I (t R D i) j (AdicCompletion.map I (proj j i) v) := by
  have h : horizontal R D j = ∑i,(wedge ℂ (t R D i) j).comp (proj j i) := by
    apply LinearMap.ext;intro u;rw [LinearMap.sum_apply];rfl
  rw [h,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← AdicCompletion.map_comp_apply,wedge_map]
theorem insert (j) {v} (h : AdicCompletion.map I (forget K R (j+1)) v=0) :
    ∃w:Fin n→Completed ℂ I j,∑i,FormalConnection.insertD ℂ I (t R D i) j (w i)=v := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have := AlgebraicBundleCut.finite ℂ R (j+1)
  obtain ⟨w,hw⟩ := exact I (horizontal R D j) (forget K R (j+1)) (ker D (j+1)) (onto K R (j+1)) h
  exact ⟨fun i => AdicCompletion.map I (proj j i) w,(split D I j w).symm.trans hw⟩
end Form
end SharpPeriods.AlgebraicBundleWitness


end

/-! ## Decomposition of forms with vanishing relative reduction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleWitness
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open FormalConnection
variable (A : AlgebraicPairs.Covering m K)
namespace Absolute
abbrev algebra (i : Cech.Index m) : Algebra ℂ (A.ring i) := (FormalConnection.absolute A).alg i
attribute [local instance] algebra
theorem tower (i : Cech.Index m) : IsScalarTower ℂ K (A.ring i) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
attribute [local instance] tower
open AlgebraicBundleRelative (forget)
theorem pull (j : ℕ) (i : Cech.Index m) (u : Omega ℂ (A.ring i) j) :
    ((quotient A).atNode i).pull j u=forget K (A.ring i) j u := by
  let q : RelativeBase.Lift (ground K).toRingHom (A.ring i) (A.ring i) := ⟨RingHom.id _,fun _ => rfl⟩
  change q.pull j u = _
  obtain ⟨v,rfl⟩ := symbol_surj ℂ u
  simp only [project_sum,map_sum,RelativeBase.Lift.pull_smul,RelativeBase.Lift.pull_symbol,map_smul,
    AlgebraicBundleRelative.forget_symbol]
  rfl
theorem cell (j : ℕ) (i : Cech.Index m) (u : (FormalConnection.absolute A).cochains.Space j i) :
    (quotient A).cell j i u=AdicCompletion.map (A.ideal i) (forget K (A.ring i) j) u := by
  apply Adic.ext
  intro l
  let h := Adic.lifts (A.ideal i) l (show Completed ℂ (A.ideal i) j from u)
  have e := ((quotient A).atNode i).lifts ((quotient A).along i) h
  exact ⟨_,(pull A j i _ ) ▸ e,Form.lift (A.ideal i) (forget K (A.ring i) j) h⟩
def Smooth := ∀i,Algebra.Smooth ℂ (A.ring i)
variable (hs : Smooth A) (x : (FormalConnection.absolute A).cochains.Cochain) (hx : (quotient A).total x=0)
include hs hx in
theorem positive (i : Cech.Index m) (j : ℕ) :
    ∃w:Fin n→(FormalConnection.absolute A).cochains.Space j i,∑l,insertCell A (D.x l) i j (w l)=
      Hartshorne.Algebras.twist (G := Cech.shape m) ℂ i • x (j+1) i := by
  have := hs i
  have hp : (quotient A).cell (j+1) i (x (j+1) i)=0 := congrFun (congrFun hx (j+1)) i
  have he : (quotient A).cell (j+1) i (Hartshorne.Algebras.twist (G := Cech.shape m) ℂ i • x (j+1) i)=0 := by
    rw [map_smulₛₗ,hp,smul_zero]
  rw [cell] at he
  exact Form.insert D (A.ideal i) j he
include hs hx in
theorem kernel : ∃w:Fin n→(FormalConnection.absolute A).cochains.Cochain,∑l,prepend A (D.x l) (w l)=x := by
  choose u hu using positive D A hs x hx
  refine ⟨fun l j i => u i j l,funext fun j => funext fun i => ?_⟩
  rw [Finset.sum_apply,Finset.sum_apply]
  cases j with
  | zero =>
    have := hs i
    have hp : (quotient A).cell 0 i (x 0 i)=0 := congrFun (congrFun hx 0) i
    rw [cell] at hp
    exact Finset.sum_const_zero.trans (Form.zero D _ hp).symm
  | succ j =>
    simp only [prepend]
    let b := Hartshorne.Algebras.twist ℂ i
    let w : Fin n → (FormalConnection.absolute A).cochains.Space (j+1) i := fun c => insertCell A (D.x c) i j (u i j c)
    change ∑c,b • w c=_
    rw [← Finset.smul_sum,show ∑ c,w c=b • _ from hu i j,smul_smul,show b*b=1 from Homotopy.Flow.twist_sq ..,one_smul]
end Absolute
end SharpPeriods.AlgebraicBundleWitness


end

/-! ## An absolute de Rham witness for the intrinsic formal Gauss–Manin operator -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleWitness
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleCech DeRham
open CategoryTheory AlgebraicGeometry
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {n m : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
open FormalConnection
variable (A : AlgebraicPairs.Covering m K)
namespace Absolute
attribute [local instance] algebra tower
variable {k : ℕ} [Algebra.Smooth ℂ K] (P : Embeddings.Generators A)
theorem of_smooth (h : ∀i,Algebra.Smooth K (A.ring i)) : Smooth A := by
  intro i
  have := h i
  exact Algebra.Smooth.comp ℂ K (A.ring i)
theorem polynomial : Smooth P.ambient := of_smooth P.ambient P.smooth
omit [Algebra.Smooth ℂ K] in
theorem pick (u : Fin n → (FormalConnection.absolute A).cochains.Cochain) (i : Fin n)
    (F : FormalConnection.Vector (D.component i) A) :
    F.contract (∑j,prepend A (D.x j) (u j))=(quotient A).total (u i) := by
  simp only [map_sum,FormalConnection.Vector.prepend_contract]
  rw [Finset.sum_eq_single i]
  · have he : D.component i (D.x i)=1 := (D.dual i i).trans (ite_eq_left rfl)
    rw [he];exact one_smul K ((quotient A).total (u i))
  · intro j _ hj
    have he : D.component i (D.x j)=0 := (D.dual i j).trans (ite_eq_right hj.symm)
    rw [he];exact zero_smul K ((quotient A).total (u j))
  simp
def Reads (k : ℕ) (y : (FormalConnection.absolute A).cochains.Cochain) (z : A.cochains.Cohomology k) :=
  ∃x:A.cochains.cycles k,(quotient A).total y=x.val ∧ A.cochains.classOf k x=z
def Witness (x : A.cochains.Cohomology k) (z : Fin n → A.cochains.Cohomology k) :=
  ∃ (y : (FormalConnection.absolute A).cochains.Cochain)
    (w : Fin n → (FormalConnection.absolute A).cochains.Cochain),
    (FormalConnection.absolute A).cochains.D y=∑j,prepend A (D.x j) (w j) ∧
    Reads A k y x ∧ ∀i,Reads A k (w i) (z i)
theorem formal (v : P.H k) :
    Witness D P.ambient v (fun i => (connection P k).apply (D.component i) v) := by
  obtain ⟨x,y,hx,_,hy,hq,h⟩ := FormalConnection.connecting P v
  obtain ⟨w,hw⟩ := kernel D _ (polynomial A P) _ hq
  refine ⟨y,w,hw.symm,⟨x,hy,hx⟩,fun i => ?_⟩
  obtain ⟨z,hz,hz'⟩ := h (D.component i)
  rw [← hw,pick] at hz
  exact ⟨z,hz.symm,hz'⟩
end Absolute
end SharpPeriods.AlgebraicBundleWitness
