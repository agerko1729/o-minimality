module

public import PeriodDeligneMinimal
public import PeriodDeligneOrientation

@[expose] public section

/-! # From a parallel line of graded forms to a parallel polarization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProportional
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems DeligneMinimal
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

section
variable {E T:Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
  (A:LinearMap.BilinForm ℂ E) (C:LinearMap.BilinForm ℂ T) (f:E≃ₗ[ℂ]T)
theorem change (t:Proportional A C f) {u v:ℂ} (hu:u≠0) (hv:v≠0) :
    Proportional (u • A) (v • C) f := by
  obtain ⟨t,ht,he⟩ := t
  refine ⟨v*t/u,div_ne_zero (mul_ne_zero hv ht) hu,fun x y => ?_⟩
  change v*C (f x) (f y)=(v*t/u)*(u*A x y)
  rw [he,←mul_assoc,←mul_assoc,div_mul_cancel₀ _ hu]
end

def Line := ∀j (x y:Schemes.Point S) (γ:Path x y),
  Proportional (B x j).H.B (B y j).H.B (act h γ j)
def Primitive := ∀x j,Minimal (lattice M d x j) (B x j).H.B
def Normalized (C:Layers M d l) := ∀x i,∃a:ℝ,0<a ∧ (C x i).H.B=(a:ℂ) • (B x i).H.B

theorem minimal : ∃C:Layers M d l,Normalized B C ∧ Primitive C := by
  choose D a ha e u using fun x i => DeligneMinimal.normalize (B x i)
  exact ⟨D,fun x i => ⟨a x i,ha x i,e x i⟩,u⟩

theorem preserves {C:Layers M d l} (v:Line h B) (e:Normalized B C) : Line h C := by
  intro i x y γ
  obtain ⟨u,hu,eu⟩ := e x i
  obtain ⟨t,ht,et⟩ := e y i
  rw [eu,et]
  exact change _ _ _ (v i x y γ) (Complex.ofReal_ne_zero.mpr hu.ne') (Complex.ofReal_ne_zero.mpr ht.ne')

theorem flat (s:Span M d l) (a:Line h B) (c:Primitive B) : Invariant h B := by
  apply (DeligneOrientation.criterion h B s).mp
  apply DeligneOrientation.local_sign
  intro i x y γ
  exact criterion _ _ _ _ _ (integral h γ i) (B x i).full (B y i).full
    (B x i).integral (B y i).integral (c x i) (c y i) (a i x y γ)

theorem parallel (s:Span M d l) (u:Line h B) :
    ∃ C:Layers M d l,Normalized B C ∧ Primitive C ∧ Invariant h C := by
  obtain ⟨C,t,m⟩ := minimal B
  exact ⟨C,t,m,flat h C s (preserves h B u t) m⟩
theorem realizes (s:Span M d l) (u:Line h B) : Realized M d l := by
  obtain ⟨C,_,_,t⟩ := parallel h B s u
  exact DeligneSystems.realizes h C s (DeligneSystems.flat h C t)

end SharpPeriods.DeligneProportional


end

/-! ## Uniqueness in rank one and in odd weight of rank two -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProportional
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems DeligneMinimal
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

section
open Hodge.Decomposition
variable {E T:Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
  {n:ℕ} (A:HodgeStructure E n) (C:HodgeStructure T n) (f:E≃ₗ[ℂ]T)
theorem detects [Nontrivial E] : ∃v w,A.B v w ≠ 0 := by
  obtain ⟨p,hp,_⟩ := DeligneOrientation.highest A
  obtain ⟨v,hv,u⟩ := (Submodule.ne_bot_iff _).mp hp
  refine ⟨v,A.conjugate v,fun e => ?_⟩
  have w := A.positive p v hv u
  rw [e,mul_zero] at w
  exact lt_irrefl _ w

theorem empty [Subsingleton E] : Proportional A.B C.B f :=
  ⟨1,one_ne_zero,fun a b => by simp [Subsingleton.elim a 0]⟩
theorem solve [Nontrivial E] (v w:ℂ)
    (q:∀a b:ℂ,a*v=b*w → ∀x y,a*C.B (f x) (f y)=b*A.B x y) :
    Proportional A.B C.B f := by
  have : Nontrivial T := f.injective.nontrivial
  have p : v≠0 := by
    intro z
    obtain ⟨a,b,p⟩ := detects C
    obtain ⟨x,rfl⟩ := f.surjective a
    obtain ⟨y,rfl⟩ := f.surjective b
    exact p (by simpa using q 1 0 (by simp [z]) x y)
  have t : w≠0 := by
    intro z
    obtain ⟨a,b,p⟩ := detects A
    exact p (by simpa using (q 0 1 (by simp [z]) a b).symm)
  exact ⟨v/w,div_ne_zero p t,fun x y => by simpa using q 1 (v/w) (by rw [one_mul,div_mul_cancel₀ _ t]) x y⟩

theorem basis {m:ℕ} (b:Module.Basis (Fin m) ℂ E) (s t:ℂ)
    (u:∀i j,s*C.B (f (b i)) (f (b j))=t*A.B (b i) (b j)) (x y:E) :
    s*C.B (f x) (f y)=t*A.B x y := by
  have e : s • (LinearMap.BilinForm.comp C.B f.toLinearMap f.toLinearMap)=t • A.B :=
    LinearMap.BilinForm.ext_basis b u
  exact LinearMap.congr_fun (LinearMap.congr_fun e x) y
theorem skew (u:Odd n) (x y:E) : A.B x y = - A.B y x := by
  rw [A.symmetric,u.neg_one_pow,neg_one_mul]
theorem self (u:Odd n) (x:E) : A.B x x=0 := by
  linear_combination (skew A u x x)/2

def Small (t n:ℕ) := t≤1 ∨ (t=2 ∧ Odd n)
theorem small [FiniteDimensional ℂ E] (u:Small (Module.finrank ℂ E) n) :
    Proportional A.B C.B f := by
  rcases subsingleton_or_nontrivial E with v|v
  · exact empty A C f
  rcases u with a|⟨a,w⟩
  · have p : 0<Module.finrank ℂ E := Module.finrank_pos
    let b := Module.finBasisOfFinrankEq ℂ E (show Module.finrank ℂ E=1 by omega)
    apply solve A C f (C.B (f (b 0)) (f (b 0))) (A.B (b 0) (b 0))
    intro s t e
    apply basis A C f b
    intro i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact e
  let b := Module.finBasisOfFinrankEq ℂ E a
  apply solve A C f (C.B (f (b 0)) (f (b 1))) (A.B (b 0) (b 1))
  intro s t e
  apply basis A C f b
  intro i j
  fin_cases i <;> fin_cases j
  · rw [self C w,self A w,mul_zero,mul_zero]
  · exact e
  · rw [skew C w,skew A w,mul_neg,mul_neg]
    exact congrArg Neg.neg e
  · rw [self C w,self A w,mul_zero,mul_zero]
end

end SharpPeriods.DeligneProportional


end

/-! ## A bilinear operation with one-dimensional values -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneProportional
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems DeligneMinimal
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

section
open Hodge.Decomposition
variable {E T Z:Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup Z] [Module ℂ Z] [FiniteDimensional ℂ Z]
  {n:ℕ} (A:HodgeStructure E n) (C:HodgeStructure T n) (f:E≃ₗ[ℂ]T)
theorem factors (r:Module.finrank ℂ Z≤1) (g:E→E→Z) (e u:Module.Dual ℂ Z)
    (s:∀x y,A.B x y=e (g x y)) (t:∀x y,C.B (f x) (f y)=u (g x y)) :
    Proportional A.B C.B f := by
  rcases subsingleton_or_nontrivial E with q|q
  · exact empty A C f
  rcases subsingleton_or_nontrivial Z with b|b
  · obtain ⟨x,y,a⟩ := detects A
    exact (a (by rw [s,Subsingleton.elim (g x y) 0,map_zero])).elim
  have q : 0<Module.finrank ℂ Z := Module.finrank_pos
  let z := Module.finBasisOfFinrankEq ℂ Z (show Module.finrank ℂ Z=1 by omega)
  apply solve A C f (u (z 0)) (e (z 0))
  intro a b c x y
  have p : a • u = b • e := z.ext fun i => Subsingleton.elim (0:Fin 1) i ▸ c
  rw [s,t]
  exact LinearMap.congr_fun p (g x y)
end

def Dimensions (M:Structure P) (d l:ℕ) := ∀x (i:Fin l),Small (Module.finrank ℂ (space M d x i)) (depth d l i)
theorem low_rank (r:Dimensions M d l) : Line h B := by
  intro i x y γ
  have : FiniteDimensional ℂ (space M d x i) := RationalHodge.finite (B x i).full
  exact small (B x i).H (B y i).H _ (r x i)

structure Claims : Prop where
  normalize : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} {M:Structure P} {d l:ℕ}
    (h:Variation M) (B:Layers M d l),Span M d l → Line h B →
      (∃C:Layers M d l,Normalized B C ∧ Primitive C ∧ Invariant h C) ∧ Realized M d l
  ranks : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} {M:Structure P} {d l:ℕ},
    Variation M → Span M d l → Dimensions M d l → (∀x,DeligneGradedPolarization.All (M x)) → Realized M d l
theorem verified : Claims where
  normalize h B s v := ⟨parallel h B s v,realizes h B s v⟩
  ranks h t r v :=
    let B := (pointwise _ _ _ h v).some
    realizes h B t (low_rank h B r)

end SharpPeriods.DeligneProportional
