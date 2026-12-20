module

public import PeriodAlgebraicBundleCompleted.Layers

@[expose] public section

/-! # Taking the homogeneous component of an exact cocycle -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : Covering m K)
variable (k : ℕ) (v : A.cochains.Cochain)
def trim : A.cochains.Cochain := fun n i => if n+(shape m).level i=k then v n i else 0
theorem member : trim A k v ∈ A.cochains.grade k := fun _ _ h => ite_eq_right h
theorem fix (h : v ∈ A.cochains.grade k) : trim A k v=v := by
  funext n i
  unfold trim
  split
  · rfl
  exact (h _ _ ‹_›).symm
theorem null : trim A k 0=0 := by funext n i; unfold trim;split <;> rfl
theorem sub (w : A.cochains.Cochain) : trim A k (v-w)=trim A k v-trim A k w := by
  funext n i
  simp only [trim,Pi.sub_apply];split
  · rfl
  exact (sub_self _).symm
theorem smul (b : K) : trim A k (b • v)=b • trim A k v := by
  funext n i
  simp only [trim,Pi.smul_apply];split
  · rfl
  exact (smul_zero _).symm

theorem trim_D : trim A (k+1) (A.cochains.D v) = A.cochains.D (trim A k v) := by
  funext n i
  by_cases h : n+(shape m).level i=k+1
  · rw [trim,ite_eq_left h]
    change A.cochains.V v n i+A.cochains.H v n i=_
    refine congrArg₂ (· + ·) ?_ ?_
    · cases n with
      | zero => rfl
      | succ n =>
        rw [Hartshorne.Algebras.V_succ,Hartshorne.Algebras.V_succ,trim,ite_eq_left (by omega)]
    rw [Hartshorne.Algebras.H_apply,Hartshorne.Algebras.H_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : (shape m).level i=(shape m).level j+1
    · rw [trim,ite_eq_left (by omega)]
    rw [A.cochains.edge_zero _ _ _ hj,LinearMap.zero_apply,LinearMap.zero_apply]
  rw [trim,ite_eq_right h]
  exact (A.cochains.raises (member A k v) n i h).symm
theorem trim_0 : trim A 0 (A.cochains.D v)=0 := by
  funext n i
  by_cases h : n+(shape m).level i=0
  · have he : n=0 := by omega
    subst n
    rw [trim,ite_eq_left h]
    change A.cochains.V v 0 i+A.cochains.H v 0 i=0
    rw [Hartshorne.Algebras.V_zero,zero_add,Hartshorne.Algebras.H_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [A.cochains.edge_zero _ j i (by omega),LinearMap.zero_apply]
  exact ite_eq_right h
theorem boundary : trim A k (A.cochains.D v) ∈ A.cochains.boundaries k := by
  cases k with
  | zero => exact trim_0 A v
  | succ k => exact ⟨_,member A k v,(trim_D A k v).symm⟩

end SharpPeriods.AlgebraicBundleCompleted


end

/-! ## The split inclusion of a homogeneous cohomology group -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    (A : Covering m K)
variable (k : ℕ)
abbrev H := A.cochains.Cohomology k
abbrev Z := A.cochains.cycles k
def up (w : Z A k) : (whole A).C.Z := ⟨w.val,w.2.2⟩
def down (w : (whole A).C.Z) : Z A k := ⟨trim A k w.val,member A k _,by
  change A.cochains.D (trim A k w.val)=0
  rw [← trim_D,show A.cochains.D w.val=0 from w.prop,null]⟩
theorem section_ (w : Z A k) : down A k (up A k w)=w := Subtype.ext (fix A k _ w.2.1)
def send (v : H A k) := (whole A).C.cls (up A k (A.cochains.representative k v))
theorem send_eq (w : Z A k) : send A k (A.cochains.classOf k w)=(whole A).C.cls (up A k w) :=
  by
    obtain ⟨x,hx⟩ := A.cochains.primitive k ((A.cochains.same k).mp
      (A.cochains.class_representative k (A.cochains.classOf k w)))
    exact ((whole A).C.equality _ _).mpr ⟨x,(A.cochains.D_eq x).trans hx⟩
def project (v : (whole A).C.H) : H A k :=
  A.cochains.classOf k (down A k ((whole A).C.onto v).choose)
theorem project_eq (w : (whole A).C.Z) :
    project A k ((whole A).C.cls w) = A.cochains.classOf k (down A k w) := by
  obtain ⟨u,hu⟩ := ((whole A).C.equality _ _).mp ((whole A).C.onto ((whole A).C.cls w)).choose_spec
  apply (A.cochains.same k).mpr
  change trim A k _ - trim A k _ ∈ _
  rw [← sub,← hu]
  exact boundary A k u
theorem left : LeftInverse (project A k) (send A k) := by
  intro x
  obtain ⟨w,rfl⟩ := A.cochains.surj k x
  rw [send_eq,project_eq,section_]
def insert : H A k →ₗ[K] (whole A).H where
  toFun := send A k
  map_add' x y := by
    obtain ⟨w,rfl⟩ := A.cochains.surj k x
    obtain ⟨u,rfl⟩ := A.cochains.surj k y
    change send A k _ = send A k _ + send A k _
    rw [← map_add,send_eq,send_eq,send_eq,← map_add];rfl
  map_smul' a x := by
    obtain ⟨w,rfl⟩ := A.cochains.surj k x
    change send A k _ = (whole A).action a (send A k _)
    rw [← map_smul,send_eq,send_eq];rfl
theorem extract (a : K) (v : (whole A).C.H) :
    project A k ((whole A).action a v)=a • project A k v := by
  obtain ⟨w,rfl⟩ := (whole A).C.onto v
  change project A k ((whole A).C.cls (((whole A).times a).z w))=_
  rw [project_eq,project_eq,← map_smul]
  exact congrArg _ (Subtype.ext (smul A k w.val a))

end SharpPeriods.AlgebraicBundleCompleted


end

/-! ## Specializing graded classes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {L : Type} [CommRing L] [Algebra ℂ L] {A : Covering m K} {B : Covering m L}
    {p : K →ₐ[ℂ] L} (u : RelativeBase.Arrow p A B)
variable (k : ℕ)
theorem part (w : A.cochains.Cochain) : u.total (trim A k w)=trim B k (u.total w) := by
  funext n i
  rw [RelativeBase.Arrow.component,trim,trim]
  split
  · rfl
  exact map_zero _
theorem send_pull (x : H A k) :
    send B k (u.induced k x)=(shift u).h (send A k x) := by
  obtain ⟨w,rfl⟩ := A.cochains.surj k x
  rw [u.induced_class,send_eq,send_eq,Map.cls];rfl
theorem project_pull (x : (whole A).C.H) :
    u.induced k (project A k x)=project B k ((shift u).h x) := by
  obtain ⟨w,rfl⟩ := (whole A).C.onto x
  rw [project_eq,u.induced_class,Map.cls,project_eq]
  exact congrArg _ (Subtype.ext (part u k w.val))
variable (A)
abbrev scalars : Module ℂ (H A k) := Module.compHom _ (algebraMap ℂ K)
attribute [local instance] scalars
local instance : IsScalarTower ℂ K (H A k) :=
  IsScalarTower.of_algebraMap_smul (R:=ℂ) (A:=K) (M:=H A k) (fun _ _ => rfl)
abbrev action : AlgebraicBundleCut.Action K (H A k) := Algebra.lsmul ℂ ℂ _ (A:=K)
theorem bounded [IsDomain K] [IsNoetherianRing K] (h : (whole A).FiniteAt) :
    ∃(a:K) (r:ℕ) (v:Fin r→H A k),a≠0 ∧ AlgebraicBundleCut.Open.Supports (action A k) v a :=
  bounded_basis _ (Bounded.inject (insert A k) (left A k).injective h)
variable {A}
def induced : H A k →ₗ[ℂ] H B k where
  toFun := u.induced k
  map_add' := map_add _
  map_smul' b x := (map_smulₛₗ (u.induced k) (algebraMap ℂ K b) x).trans (congrArg (· • _) (p.commutes b))
theorem graded : AlgebraicBundleCut.Semi (action A k) (action B k) p (induced u k) :=
  map_smulₛₗ (u.induced k)
theorem away (a : K) (h : AlgebraicBundleCut.Open.Extension (whole A).action (whole B).action p (shift u).h a) :
    AlgebraicBundleCut.Open.Extension (action A k) (action B k) p (induced u k) a := by
  refine ⟨graded u k,fun x hx => ?_,fun y => ?_⟩
  · have he : (shift u).h (send A k x)=0 := by
      rw [← send_pull,show u.induced k x=0 from hx]
      exact map_zero (insert B k)
    obtain ⟨n,hn⟩ := h.kill _ he
    exact ⟨n,(left A k).injective ((map_smul (insert A k) _ _).trans (hn.trans (map_zero (insert A k)).symm))⟩
  obtain ⟨n,x,hx⟩ := h.lift (send B k y)
  refine ⟨n,project A k x,?_⟩
  change u.induced k _ = p (a^n) • y
  rw [project_pull,hx,extract,left B k y]

end SharpPeriods.AlgebraicBundleCompleted


end

/-! ## Specialization for a free total group -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {L : Type} [CommRing L] [Algebra ℂ L] {A : Covering m K} {B : Covering m L}
    {p : K →ₐ[ℂ] L} (u : RelativeBase.Arrow p A B)
open AlgebraicBundleCut (Frame)
attribute [local instance] scalar scalars
def Basis (A : Covering m K) (k) {r : ℕ} (v : Fin r → H A k) := Frame (action A k) v
def Free (A : Covering m K) : Prop := ∃ (r:ℕ) (v:Fin r→(whole A).C.H),Frame (whole A).action v
variable (g : K)
structure Slice : Prop where
  inj : Injective ((whole A).times g).f
  onto : Surjective (shift u).f
  exact' : ((whole A).times g).f.range=(shift u).f.ker
  regular : g∈nonZeroDivisors K
  cover : Surjective p
  kill : p g=0

namespace Slice
variable {g u} (h : Slice u g)
include h
theorem middle : ((whole A).action g).range=(shift u).h.ker :=
  ((whole A).times g).middle (shift u) h.inj h.onto h.exact'
theorem last (f : Free A) : Surjective (shift u).h := by
  obtain ⟨r,v,hv⟩ := f
  exact ((whole A).times g).right (shift u) h.inj h.onto h.exact' (Frame.inj _ v hv h.regular)
theorem free (f : Free A) : Free B := by
  have he := h.last f
  obtain ⟨r,v,hv⟩ := f
  exact ⟨r,_,hv.quot ((whole A).lifts _ _ _ (semi u)) h.cover he h.kill fun _ hx => h.middle.ge hx⟩
theorem end' (f : Free A) (k) : Surjective (induced u k) := by
  intro v
  obtain ⟨w,hw⟩ := h.last f (send B k v)
  exact ⟨project A k w,(project_pull u k w).trans ((congrArg _ hw).trans (left B k v))⟩
theorem kernel (k) (x : H A k) (he : induced u k x=0) : ∃ y,action A k g y=x := by
  have hx : (shift u).h (send A k x)=0 := by
    rw [← send_pull,show u.induced k x=0 from he]
    exact map_zero (insert B k)
  obtain ⟨v,hv⟩ := h.middle.ge hx
  exact ⟨project A k v,(extract A k g v).symm.trans ((congrArg _ hv).trans (left A k x))⟩
set_option maxHeartbeats 700000 in
theorem basis (f : Free A) {k r : ℕ} {v : Fin r → H A k} (e : Basis A k v) : Basis B k (u.induced k ∘ v) :=
  Frame.quot (f:=induced u k) (α:=action A k) (β:=action B k) e (graded u k) h.cover (h.end' f k) h.kill (h.kernel k)
end Slice

end SharpPeriods.AlgebraicBundleCompleted


end

/-! ## Torsion detected by failure of base change one degree below -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleUnion AlgebraicBundleSaturated AlgebraicBundleAdic
open AlgebraicBundleDiagram (flag forward)
open AlgebraicPairs Cech
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {L : Type} [CommRing L] [Algebra ℂ L] {A : Covering m K} {B : Covering m L}
    {p : K →ₐ[ℂ] L} (u : RelativeBase.Arrow p A B)
attribute [local instance] scalar scalars
namespace Slice
variable {g : K} {u} (h : Slice u g)
include h
theorem lifts {k : ℕ} (hs : Surjective (u.induced k)) (z : Z B k) :
    ∃ w : (whole A).C.Z,(shift u).z w=up B k z := by
  obtain ⟨x,hx⟩ := hs (B.cochains.classOf k z)
  obtain ⟨v,rfl⟩ := A.cochains.surj k x
  have he := congrArg (send B k) hx
  rw [send_pull,send_eq,send_eq,Map.cls] at he
  obtain ⟨y,hy⟩ := ((whole B).C.equality _ _).mp he
  obtain ⟨a,rfl⟩ := h.onto y
  let t : (whole A).C.Z := ⟨(whole A).C.d a,(whole A).C.square a⟩
  refine ⟨up A k v-t,Subtype.ext ?_⟩
  change (shift u).f ((up A k v).val - (whole A).C.d a)=(up B k z).val
  rw [map_sub,← Map.chain,hy]
  exact sub_sub_cancel _ _
theorem torsion (k : ℕ) (hs : ∀j<k,Surjective (u.induced j)) (x : H A k) (he : g • x=0) : x=0 := by
  obtain ⟨v,rfl⟩ := A.cochains.surj k x
  rw [← map_smul,← (A.cochains.classOf k).map_zero,A.cochains.same,Submodule.coe_zero,sub_zero] at he
  obtain ⟨a,ha⟩ : ∃ a:A.cochains.Cochain,A.cochains.D a=v.val := by
    cases k with
    | zero =>
      exact ⟨0,(map_zero _).trans (h.inj ((map_zero _).trans he.symm))⟩
    | succ j =>
      obtain ⟨w,hw,hn⟩ := he
      have hv : u.total w ∈ B.cochains.cycles j := by
        refine ⟨u.graded _ hw,?_⟩
        change B.cochains.D (u.total w)=0
        rw [← u.differential,hn]
        exact h.exact'.le ⟨v.val,rfl⟩
      obtain ⟨y,hy⟩ := h.lifts (hs _ (Nat.lt_succ_self _)) ⟨u.total w,hv⟩
      have hh : w-y.val ∈ (shift u).f.ker := by
        change (shift u).f (w-y.val)=0
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hy).symm
      obtain ⟨l,hl⟩ := h.exact'.ge hh
      refine ⟨l,h.inj ?_⟩
      change g • A.cochains.D l = g • v.val
      rw [← map_smul,show g • l=w-y.val from hl,map_sub,show A.cochains.D y.val=0 from y.prop,sub_zero]
      exact hn
  apply (left A k).injective
  rw [send_eq]
  change (whole A).C.cls (up A k v) = (insert A k) 0
  rw [map_zero]
  change (whole A).C.cls (up A k v)=(0 : (whole A).C.H)
  rw [← (whole A).C.cls.map_zero]
  exact ((whole A).C.equality _ _).mpr ⟨a,ha.trans (sub_zero _).symm⟩
end Slice

end SharpPeriods.AlgebraicBundleCompleted


end

/-! ## Graded comparison, torsion and freeness on restrictions -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCompleted

open AlgebraicPairs
structure Claims : Prop where
  split : ∀ {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K) (k : ℕ),
    LeftInverse (project A k) (send A k)
  cut : ∀ {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {m : ℕ} {A : Covering m K} {B : Covering m L} {p : K →ₐ[ℂ] L}
    (u : RelativeBase.Arrow p A B) (g : K), Slice u g →
    (∀ k, (∀ j<k, Surjective (u.induced j)) → ∀w:H A k, g • w=0 → w=0) ∧
    (Free A → Free B ∧ ∀ k r (v:Fin r → H A k), Basis A k v → Basis B k (u.induced k ∘ v))
theorem verified : Claims where
  split := @left
  cut _ _ h := ⟨h.torsion,fun s => ⟨h.free s,fun _ _ _ e => h.basis s e⟩⟩

end SharpPeriods.AlgebraicBundleCompleted
