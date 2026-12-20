module

public import PeriodDeligneGeometry
public import PeriodDeligneTate
public import PeriodDeligneExcision

@[expose] public section

/-! # Descent of mixed Hodge structures by a rational comparison -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTransport
open DeligneGeometry RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} (f : V ≃ₗ[ℂ] U)

theorem back (e : Agrees f L K) : Agrees f.symm K L := by
  intro u;rw [← e,f.apply_symm_apply]

theorem preimage (e : Agrees f L K) : f.symm '' K=L := by
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩;exact (back f e u).mpr hu
  exact fun v hv => ⟨f v,(e v).mpr hv,f.symm_apply_apply _⟩

theorem full (e : Agrees f L K) (h : Hodge.Full K) : Hodge.Full L := by
  obtain ⟨n,g,hg⟩ := h
  refine ⟨n,g.trans f.symm,?_⟩
  rw [← preimage f e,hg,← range_comp];rfl

theorem spans (e : Agrees f L K) (h : Submodule.span ℂ K=⊤) :
    Submodule.span ℂ L=⊤ := by
  rw [← preimage f e,show f.symm '' K=f.symm.toLinearMap '' K from rfl,
    ← Submodule.map_span,h,Submodule.map_top,LinearMap.range_eq_top.mpr f.symm.surjective]

abbrev pull (S : Submodule ℂ U) := S.comap f.toLinearMap

theorem defined (e : Agrees f (fractions L) (fractions K)) {S : Submodule ℂ U}
    (h : Rational K S) : Rational L (pull f S) := by
  apply (rational_iff _ _).mpr
  let t := RationalHodge.restrict f (T:=pull f S) (T':=S) (fun _ => Iff.rfl)
  exact spans t (fun x => e x.val) ((rational_iff _ _).mp h)

theorem both (e : Agrees f (fractions L) (fractions K)) (S : Submodule ℂ U) :
    Rational L (pull f S) ↔ Rational K S := by
  refine ⟨fun p => ?_,defined f e⟩
  rw [← show pull f.symm (pull f S)=S by
    ext u;change f (f.symm u)∈S ↔ _;rw [f.apply_symm_apply]]
  exact defined f.symm (back f e) p

end SharpPeriods.DeligneTransport


end

/-! ## The unique mixed Hodge structure inducing the given one -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTransport
open DeligneGeometry RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} (f : V ≃ₗ[ℂ] U)

open Deligne
variable (v : Hodge.Full L) (e : Agrees f (fractions L) (fractions K)) (M : Mixed K)
abbrev order := (Submodule.orderIsoMapComap f).symm
theorem order_eq (S : Submodule ℂ U) : order f S=pull f S := rfl

abbrev hodge := (order f) ∘ M.F
abbrev weight := (order f) ∘ M.W
theorem down : Antitone (hodge f M) := (order f).monotone.comp_antitone M.down

def flags := (Conjugation.lattice v).flags (hodge f M) (down f M)

include e in
theorem flag (s : Bool) (p : ℤ) : (flags f v M).flag s p=order f (M.flags.flag s p) := by
  cases s
  · rfl
  ext x
  change f (conjugate v x)∈M.F p ↔ conjugate M.full (f x)∈M.F p
  have eq : conjugate M.full (f x)=f (conjugate v x) :=
    RationalHodge.natural v M.full f.toLinearMap (fun y h => (e y).mpr (integral _ h)) x
  rw [eq]

include e in
theorem opposition (n : ℤ) : Opposed (flags f v M) (weight f M) n := by
  constructor
  · intro s p
    simp only [flag f v e,weight,comp_apply,← map_inf,← map_sup]
    exact (order f).monotone ((M.opposed n).spans s p)
  intro s p x hx y hy g
  rw [flag f v e] at hx hy
  change f (x+y)∈M.W (n-1) at g
  rw [map_add] at g
  exact (M.opposed n).disjoint s p (f x) hx (f y) hy g

def descend : Mixed L where
  full := v
  W := weight f M
  F := hodge f M
  down := down f M
  up := (order f).monotone.comp M.up
  bounds := by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := M.bounds
    exact ⟨⟨i,by simp only [weight,comp_apply,hi,map_bot]⟩,
      ⟨j,by simp only [weight,comp_apply,hj,map_top]⟩⟩
  ends := by
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := M.ends
    exact ⟨⟨i,by simp only [hodge,comp_apply,hi,map_top]⟩,
      ⟨j,by simp only [hodge,comp_apply,hj,map_bot]⟩⟩
  rational i := defined f e (M.rational i)
  opposed := opposition f v e M

theorem maps : (descend f v e M).Maps M f.toLinearMap :=
  ⟨fun x h => (e x).mpr (integral _ h),fun _ => le_rfl,fun _ => le_rfl⟩

theorem unique (N : Mixed L) (h : N.Maps M f.toLinearMap) : N=descend f v e M :=
  Mixed.independent h.weight h.hodge

def identify (t : Agrees f L K) : Mixed L :=
  descend f (full f t M.full) (agrees_fractions f t) M

theorem identifies (t : Agrees f L K) : (identify f M t).Maps M f.toLinearMap :=
  maps _ _ _ _

end SharpPeriods.DeligneTransport


end

/-! ## Tate grades and composition of comparison maps -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTransport
open DeligneGeometry RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} (f : V ≃ₗ[ℂ] U)

variable (v : Hodge.Full L) (e : Agrees f (fractions L) (fractions K)) (M : Mixed K)

theorem tate (t : DeligneTate.graded M) : DeligneTate.graded (descend f v e M) := by
  let N := descend f v e M
  have b := (DeligneTate.iff_tate M).mp t
  refine (DeligneTate.iff_tate N).mpr ⟨v,N.rational,N.up,N.down,N.bounds,fun i => ?_,fun i => ?_⟩
  · exact congrArg (order f) (b.even i)
  exact (order f).isCompl (b.compl i)

variable {A : Type} [AddCommGroup A] [Module ℂ A] {J : Set A}

theorem lift {N : Mixed J} {g : A →ₗ[ℂ] V} (b : N.Maps M (f.toLinearMap.comp g)) :
    N.Maps (descend f v e M) g :=
  ⟨fun _ h => (e _).mp (b.rational h),b.weight,b.hodge⟩

theorem comp {S : Mixed L} {T : Mixed J} {u : V →ₗ[ℂ] U} {g : U →ₗ[ℂ] A}
    (h : S.Maps M u) (p : M.Maps T g) : S.Maps T (g.comp u) := by
  refine ⟨fun x hx => ?_,fun i _ a => p.weight i (h.weight i a),
    fun i _ a => p.hodge i (h.hodge i a)⟩
  obtain ⟨n,hn,t⟩ := h.rational hx
  obtain ⟨m,hm,r⟩ := p.rational t
  exact ⟨m*n,Nat.mul_pos hm hn,by rw [mul_smul,LinearMap.comp_apply,← map_nsmul];exact r⟩

theorem inverse : M.Maps (descend f v e M) f.symm.toLinearMap := by
  refine ⟨fun u hu => (back f e u).mpr (integral _ hu),fun i u h => ?_,fun i u h => ?_⟩
  · change f (f.symm u)∈M.W i
    rwa [f.apply_symm_apply]
  change f (f.symm u)∈M.F i
  rwa [f.apply_symm_apply]

include v e in
theorem existence : ∃! N:Mixed L,N.Maps M f.toLinearMap :=
  ⟨descend f v e M,maps f v e M,unique f v e M⟩

end SharpPeriods.DeligneTransport


end

/-! ## Canonical comparison on the Betti lattice -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneTransport
open DeligneGeometry RationalHodge
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  {L : Set V} {K : Set U} (f : V ≃ₗ[ℂ] U)

variable {f}
theorem reflects {M : Mixed L} {N : Mixed K} (u : V →ₗ[ℂ] U)
    (hi : Injective u) (h : M.Maps N u) (i : ℤ) :
    (N.W i).comap u=M.W i ∧ (N.F i).comap u=M.F i := by
  have e (S : Submodule ℂ V) (T : Submodule ℂ U) (t : S.map u=T⊓u.range) :
      T.comap u=S := by
    ext x;change u x∈T ↔ x∈S
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := t.ge ⟨hx,x,rfl⟩
      exact hi he ▸ hy
    exact fun hx => (t.le ⟨x,hx,rfl⟩).1
  exact ⟨e _ _ (h.strict i).2,e _ _ (h.strict i).1⟩

theorem common {P M : Mixed L} {N : Mixed K} (u : V →ₗ[ℂ] U)
    (hi : Injective u) (h : M.Maps N u) (t : P.Maps N u) : M=P :=
  Mixed.independent (fun i => (h.weight i).trans_eq (reflects u hi t i).1)
    (fun i => (h.hodge i).trans_eq (reflects u hi t i).2)

open RelativeBetti CategoryTheory
variable {P Q : TopPair.{0}} (g : P ⟶ Q) (k : ℕ) (s : IsIso ((RelativeBetti.integral k).map g))
  (M : Mixed (lattice P k))

def onPair : Mixed (lattice Q k) :=
  identify (DeligneExcision.dual g k s) M (DeligneExcision.exact_lattice g k s)

theorem onPair_maps : (onPair g k s M).Maps M (RelativeBetti.pull k g) :=
  identifies _ _ _

include s in
theorem canonical : ∃!N:Mixed (lattice Q k),N.Maps M (RelativeBetti.pull k g) :=
  existence (DeligneExcision.dual g k s) (onPair g k s M).full
    (agrees_fractions _ (DeligneExcision.exact_lattice g k s)) M

structure Claims : Prop where
  rational : ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L : Set V} {K : Set U} (f : V ≃ₗ[ℂ] U),Hodge.Full L → Agrees f (fractions L) (fractions K) →
      ∀M:Mixed K,∃! N:Mixed L,N.Maps M f.toLinearMap
  betti : ∀ {P Q : TopPair.{0}} (g : P ⟶ Q) (k : ℕ), IsIso ((RelativeBetti.integral k).map g) →
    ∀M : Mixed (lattice P k), ∃!N:Mixed (lattice Q k),N.Maps M (RelativeBetti.pull k g)
  comparison : ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L : Set V} {K : Set U} {P M : Mixed L} {N : Mixed K} (u : V →ₗ[ℂ] U),
      Injective u → M.Maps N u → P.Maps N u → M=P

theorem verified : Claims := ⟨@existence,@canonical,@common⟩

end SharpPeriods.DeligneTransport
