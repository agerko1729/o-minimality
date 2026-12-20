module

public import PeriodDelignePolarizedSub

@[expose] public section

/-! # Rational constraints in integral coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEquations
open Hodge RationalHodge Module
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {M:Set U} {n:ℕ}
abbrev RatValue (x:ℂ) := ∃q:ℚ,(q:ℂ)=x
abbrev Allowed (L:Set V) (f:Dual ℂ V) := ∀v∈L,RatValue (f v)
theorem on_frac {f:Dual ℂ V} (h:Allowed L f) {v:V} (t:v∈fractions L) : RatValue (f v) := by
  obtain ⟨n,hn,g⟩ := t
  obtain ⟨q,hq⟩ := h _ g
  refine ⟨q/n,?_⟩
  rw [Rat.cast_div,Rat.cast_natCast,hq,map_nsmul,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')

abbrev lattice (D:Vec n ≃ₗ[ℂ]V) := range (D ∘ intVector)
variable (D:Vec n≃ₗ[ℂ]V)
abbrev coord (i:Fin n) : Dual ℂ V := (LinearMap.proj i).comp D.symm.toLinearMap
theorem coordinates (i:Fin n) : Allowed (lattice D) (coord D i) := by
  rintro _ ⟨a,rfl⟩
  refine ⟨a i,?_⟩
  change ((a i : ℚ):ℂ) = D.symm (D (intVector a)) i
  rw [Rat.cast_intCast,LinearEquiv.symm_apply_apply];rfl

abbrev atom (i:Fin n) := D (Pi.basisFun ℂ (Fin n) i)
theorem integer (i:Fin n) : atom D i∈lattice D := ⟨_,congrArg D (integers_unit i)⟩
theorem expand (z:Vec n) : ∑i,z i • atom D i=D z := by
  let C := Pi.basisFun ℂ (Fin n)
  have e := congrArg D (C.sum_repr z)
  simpa only [C,Pi.basisFun_repr,map_sum,map_smul] using e

abbrev project (g:ℂ→ₗ[ℚ]ℚ) (v:V) := D (fun i => (g (D.symm v i):ℂ))
theorem integral_project (g:ℂ→ₗ[ℚ]ℚ) (v:V) : project D g v∈fractions (lattice D) := by
  obtain ⟨m,hm,h⟩ := common (fun i => g (D.symm v i))
  choose a ha using h
  refine ⟨m,hm,a,?_⟩
  unfold project
  rw [←map_nsmul D]
  exact congrArg D (funext ha)

end SharpPeriods.DeligneEquations


end

/-! ## Projections onto rational coefficients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEquations
open Hodge RationalHodge Module
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {M:Set U} {n:ℕ}
theorem linear (g:ℂ→ₗ[ℚ]ℚ) {x:ℂ} (h:RatValue x) (y:ℂ) : (g (y*x):ℂ)=(g y:ℂ)*x := by
  obtain ⟨a,rfl⟩ := h
  rw [mul_comm,←Rat.smul_def,map_smul,smul_eq_mul,Rat.cast_mul,mul_comm]
theorem normalized : ∃g:ℂ→ₗ[ℚ]ℚ,g 1=1 := by
  exact Module.Projective.exists_dual_eq_one ℚ (show (1:ℂ)≠0 from one_ne_zero)
theorem fixes {g:ℂ→ₗ[ℚ]ℚ} (hg:g 1=1) {x:ℂ} (h:RatValue x) : (g x:ℂ)=x := by
  simpa [hg] using linear g h 1

variable (D:Vec n≃ₗ[ℂ]V)
theorem commutes {f:Dual ℂ V} (h:Allowed (lattice D) f) (g:ℂ→ₗ[ℚ]ℚ) (v:V) :
    f (project D g v)=(g (f v):ℂ) := by
  let z := D.symm v
  have q : v=∑i,z i • atom D i := ((expand D z).trans (D.apply_symm_apply v)).symm
  change f (D (fun i => (g (z i):ℂ)))=_
  rw [←expand,q,map_sum,map_sum,map_sum,Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,linear g (h _ (integer D i))]

theorem recovers (v:V) : ∃(m:ℕ) (a:Fin m→ℂ) (g:Fin m→ℂ→ₗ[ℚ]ℚ),
    ∑j,a j • project D (g j) v=v := by
  obtain ⟨m,a,g,t⟩ := DeligneRational.projections (D.symm v)
  refine ⟨m,a,g,D.symm.injective ?_⟩
  simp only [map_sum,map_smul,project,LinearEquiv.symm_apply_apply]
  funext i
  rw [Finset.sum_apply]
  exact t i

end SharpPeriods.DeligneEquations


end

/-! ## Existence of rational solutions and spanning of the homogeneous solution space -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEquations
open Hodge RationalHodge Module
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {M:Set U} {n:ℕ}
variable (v:Full L) {I:Type} (u:I→Dual ℂ V) (r:∀i,Allowed L (u i))
include v r in
theorem solve (x:V) (h:∀i,RatValue (u i x)) : ∃y∈fractions L,∀i,u i y=u i x := by
  obtain ⟨n,D,rfl⟩ := v
  obtain ⟨g,hg⟩ := normalized
  exact ⟨project D g x,integral_project D g x,fun i => (commutes D (r i) g x).trans (fixes hg (h i))⟩

include v r in
theorem kernel (S:Submodule ℂ V) (e:∀x,x∈S ↔ ∀i,u i x=0) : Rational L S := by
  obtain ⟨n,D,rfl⟩ := v
  refine (rational_iff _ _).mpr (top_unique fun z _ => ?_)
  obtain ⟨m,a,g,t⟩ := recovers D z.val
  have q (j) : project D (g j) z.val∈S := by
    refine (e _).mpr fun i => ?_
    rw [commutes D (r i),(e _).mp z.prop i,map_zero,Rat.cast_zero]
  let x : Fin m→S := fun j => ⟨_,q j⟩
  have h : ∑j,a j • x j=z := Subtype.ext (by rw [Submodule.coe_sum];exact t)
  rw [←h]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (integral_project D _ _))

variable (w:Full M) (f:V→ₗ[ℂ]U) (t:MapsTo f L (fractions M))
include v w t in
theorem rational : Rational L f.ker := by
  obtain ⟨n,D,rfl⟩ := w
  refine kernel v (fun i => (coord D i).comp f) (fun i _ h => on_frac (coordinates D i) (t h)) _ fun x => ?_
  change f x=0 ↔ ∀i,D.symm (f x) i=0
  exact ⟨fun h i => by rw [h,map_zero];rfl,fun e => D.symm.injective ((funext e).trans (map_zero _).symm)⟩

include v w t r in
theorem preimage (x:V) (hx:f x∈fractions M) (a:∀i,u i x=0) :
    ∃y∈fractions L,f y=f x ∧ ∀i,u i y=0 := by
  obtain ⟨n,D,rfl⟩ := w
  let z : Fin n ⊕ I→Dual ℂ V := Sum.elim (fun i => (coord D i).comp f) u
  have l : ∀i,Allowed L (z i) := Sum.rec (fun i _ h => on_frac (coordinates D i) (t h)) r
  have c : ∀i,RatValue (z i x) := Sum.rec (fun i => on_frac (coordinates D i) hx)
    (fun i => ⟨0,(Rat.cast_zero).trans (a i).symm⟩)
  obtain ⟨y,hy,p⟩ := solve v z l x c
  exact ⟨y,hy,D.symm.injective (funext fun j => p (.inl j)),fun j => (p (.inr j)).trans (a j)⟩

end SharpPeriods.DeligneEquations


end

/-! ## Rational descent for filtered linear systems -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneEquations
open Hodge RationalHodge Module
variable {V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {M:Set U} {n:ℕ}
structure Claims : Prop where
  solve : ∀{V:Type} [AddCommGroup V] [Module ℂ V] {L:Set V},Full L →
    ∀{I:Type} (u:I→Dual ℂ V),(∀i,Allowed L (u i)) →
    ∀x:V,(∀i,RatValue (u i x)) → ∃y∈fractions L,∀i,u i y=u i x
  kernel : ∀{V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {M:Set U},Full L → Full M → ∀f:V→ₗ[ℂ]U,MapsTo f L (fractions M) → Rational L f.ker
  preimage : ∀{V U:Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {L:Set V} {M:Set U},Full L → ∀{I:Type} (u:I→Dual ℂ V),(∀i,Allowed L (u i)) →
    Full M → ∀f:V→ₗ[ℂ]U,MapsTo f L (fractions M) → ∀x:V,f x∈fractions M → (∀i,u i x=0) →
      ∃y∈fractions L,f y=f x ∧ ∀i,u i y=0
theorem verified : Claims := ⟨@solve,@rational,@preimage⟩

end SharpPeriods.DeligneEquations
