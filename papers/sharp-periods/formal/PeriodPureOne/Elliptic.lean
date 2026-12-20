module

public import PeriodPureOne.Area

@[expose] public section

/-! # Uniqueness and positivity of the primitive rank-two Riemann form. -/

noncomputable section

open Set Function
open scoped Classical ComplexOrder
namespace SharpPeriods.PureOne
open RationalHodge FiniteHodge PureDegeneration PureRotation Hodge.Decomposition
variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (h : Hodge.Full L)

variable {M : Submodule ℂ V}

structure Generator (M : Submodule ℂ V) where
  v : V
  mem : v∈M
  nz : v≠0
  span : ∀x∈M,∃a : ℂ,x=a • v

theorem generator (hr : Module.finrank ℂ M=1) : Nonempty (Generator M) := by
  have : Module.Finite ℂ M := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial M := Module.finrank_pos_iff.mp (show 0 < Module.finrank ℂ M by omega)
  obtain ⟨v,hv⟩ := exists_ne (0:M)
  refine ⟨v.val,v.prop,fun e => hv (Subtype.ext e),fun x hx => ?_⟩
  obtain ⟨a,ha⟩ := exists_smul_eq_of_finrank_eq_one hr hv ⟨x,hx⟩
  exact ⟨a,congrArg Subtype.val ha.symm⟩

namespace Generator
variable {h} (f : Generator M) {B : Bil V} (b : IntegralArea h B)
variable (o : IsCompl M (bar h M))

include o in
theorem chart (x : V) : ∃a b : ℂ,x = a • f.v + b • cc h f.v := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (show x∈M ⊔ bar h M by rw [o.sup_eq_top]; trivial)
  obtain ⟨a,rfl⟩ := f.span u hu
  obtain ⟨b,hb⟩ := f.span (cc h v) hv
  refine ⟨a,star b,?_⟩
  rw [←involution h v,hb,map_smulₛₗ];rfl

def size (h : Hodge.Full L) (B : Bil V) := Complex.I * B f.v (cc h f.v)

include b in
theorem size_real : (f.size h B).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  change star (Complex.I * B f.v (cc h f.v))=_
  rw [star_mul',b.real,involution,b.skew]
  simp [size]

include b in
theorem eval (a c d e : ℂ) :
    B (a • f.v + c • cc h f.v) (d • f.v + e • cc h f.v) =
      (a*e-c*d)*B f.v (cc h f.v) := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    b.self,b.skew (cc h f.v) f.v]
  ring

include b o in
theorem nonzero : B f.v (cc h f.v)≠0 := by
  intro hz
  obtain ⟨x,_,y,_,u⟩ := b.unit
  obtain ⟨a,c,rfl⟩ := f.chart o x
  obtain ⟨d,e,rfl⟩ := f.chart o y
  rw [f.eval b,hz,mul_zero] at u
  exact zero_ne_one u

include b o in
theorem choice : ∃C,IntegralArea h C ∧ 0 < f.size h C := by
  have e := f.size_real b
  have g : (f.size h B).re≠0 := fun p =>
    mul_ne_zero Complex.I_ne_zero (f.nonzero b o) (Complex.ext p e)
  rcases lt_or_gt_of_ne g with l|l
  · have t : f.size h (-B) = -f.size h B := by simp [size]
    refine ⟨-B,b.neg,?_⟩
    rw [t]
    exact RCLike.pos_iff.mpr ⟨neg_pos.mpr l,neg_eq_zero.mpr e⟩
  exact ⟨B,b,RCLike.pos_iff.mpr ⟨l,e⟩⟩

end Generator

variable {h} (f : Generator M)
variable {B C : Bil V} (b : IntegralArea h B) (c : IntegralArea h C)
variable (o : IsCompl M (bar h M))

include f b c o in
theorem two_choices : C=B ∨ C= -B := by
  obtain ⟨x,hx,y,hy,u⟩ := b.unit
  obtain ⟨k,hk⟩ := c.integral _ hx _ hy
  change (k:ℂ)=C x y at hk
  have e (v w : V) : C v w=(k:ℂ)*B v w := by
    rw [hk,←one_mul (C v w),←u]
    obtain ⟨a,a',rfl⟩ := f.chart o v
    obtain ⟨d,d',rfl⟩ := f.chart o w
    obtain ⟨g,g',rfl⟩ := f.chart o x
    obtain ⟨t,t',rfl⟩ := f.chart o y
    rw [f.eval b,f.eval c,f.eval c,f.eval b]
    ring
  obtain ⟨v,hv,w,hw,p⟩ := c.unit
  obtain ⟨l,hl⟩ := b.integral _ hv _ hw
  change (l:ℂ)=B v w at hl
  rw [e,←hl,←Int.cast_mul,Int.cast_eq_one] at p
  rcases Int.eq_one_or_neg_one_of_mul_eq_one p with r|r
  · left; ext a t; simp [e,r]
  right; ext a t; simp [e,r]

include b in
theorem positive (half : Module.finrank ℂ V=2*Module.finrank ℂ M) (t : 0<f.size h B) :
    Riemann h M B where
  half := half
  integral := b.integral
  skew := b.skew
  real := b.real
  isotropic x hx y hy := by
    obtain ⟨a,rfl⟩ := f.span _ hx
    obtain ⟨d,rfl⟩ := f.span _ hy
    simp [b.self]
  positive x hx hn := by
    obtain ⟨a,rfl⟩ := f.span _ hx
    have e : a≠0 := fun ha => hn (by rw [ha,zero_smul])
    have hp : 0 < a*star a := by
      rw [Complex.star_def,Complex.mul_conj]
      exact RCLike.pos_iff.mpr ⟨Complex.normSq_pos.mpr e,rfl⟩
    rw [map_smulₛₗ (cc h),map_smul (B _),map_smul B,LinearMap.smul_apply]
    change 0 < Complex.I * (star a * (a * B f.v (cc h f.v)))
    convert mul_pos hp t using 1
    unfold Generator.size
    ring

theorem elliptic (h : Hodge.Full L) (M : Submodule ℂ V) (r : Module.finrank ℂ V=2)
    (s : Module.finrank ℂ M=1) (d : Disjoint M (bar h M)) :
    ∃!B, IntegralArea h B ∧ Riemann h M B := by
  have hr : Module.finrank ℂ V=2*Module.finrank ℂ M := by omega
  have op := (half h M d).mpr hr
  obtain ⟨B,b⟩ := exists_area h r
  obtain ⟨f⟩ := generator s
  obtain ⟨C,c,t⟩ := f.choice b op
  refine ⟨C,⟨c,positive f c hr t⟩,fun D u => ?_⟩
  rcases two_choices f c u.1 op with e|e
  · exact e
  have ht := u.2.positive _ f.mem f.nz
  rw [e,LinearMap.neg_apply,LinearMap.neg_apply,mul_neg] at ht
  exact (not_lt_of_ge t.le (neg_pos.mp ht)).elim

end SharpPeriods.PureOne
