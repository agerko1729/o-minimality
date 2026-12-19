module

public import PeriodHomotopy.Homotopic
public import PeriodEmbeddings.Envelope
public import PeriodEmbeddings.Intrinsic

@[expose] public section

/-!
# Linear interpolation of the polynomial generators

Two maps equal modulo the ideal have a
polynomial homotopy which preserves the ideal
at every parameter.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical

namespace SharpPeriods.Homotopy

variable {K B : Type} [CommRing K] [CommRing B] [Algebra K B] [Algebra ℂ B]
    {ι : Type} (f g : MvPolynomial ι K →ₐ[K] B) (t : ℝ)

def mix (a b : B) (t : ℝ) := a + (t:ℂ) • (b-a)

def interpolate : MvPolynomial ι K →ₐ[K] B :=
  MvPolynomial.aeval (fun i => mix (f (MvPolynomial.X i)) (g (MvPolynomial.X i)) t)

theorem interpolate_X (i : ι) : interpolate f g t (MvPolynomial.X i) =
    mix (f (MvPolynomial.X i)) (g (MvPolynomial.X i)) t := MvPolynomial.aeval_X _ _

theorem start : interpolate f g 0 = f := MvPolynomial.algHom_ext fun i => by simp [interpolate_X,mix]

theorem finish : interpolate f g 1 = g := MvPolynomial.algHom_ext fun i => by simp [interpolate_X,mix]

theorem congruent {J : Ideal B} (h : ∀ x, f x - g x ∈ J) (p : MvPolynomial ι K) :
    interpolate f g t p - f p ∈ J := by
  have he : (Ideal.Quotient.mkₐ K J).comp (interpolate f g t) = (Ideal.Quotient.mkₐ K J).comp f := by
    apply MvPolynomial.algHom_ext
    intro i
    have hu : g (MvPolynomial.X i) - f (MvPolynomial.X i) ∈ J := by
      rw [← neg_sub]
      exact J.neg_mem (h _)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,interpolate_X,mix,Algebra.smul_def,map_add,map_mul]
    have hv : Ideal.Quotient.mkₐ K J (g (MvPolynomial.X i) - f (MvPolynomial.X i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hu
    rw [hv,mul_zero,add_zero]
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun he p)

theorem varies (p : MvPolynomial ι K) : ∃ u, Curve (fun t => interpolate f g t p) u := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have he (t) : interpolate f g t (MvPolynomial.C c) = algebraMap K B c := (interpolate f g t).commutes _
    simp only [he]
    exact ⟨_,Curve.const _⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨_,hp.choose_spec.add hq.choose_spec⟩
  | mul_X p i hp =>
    let a := f (MvPolynomial.X i)
    let b := g (MvPolynomial.X i)
    have h := (Curve.const a).add (Curve.line (b-a))
    simp only [map_mul,interpolate_X]
    exact ⟨_,hp.choose_spec.bilinear h (LinearMap.mul ℂ B)⟩

end SharpPeriods.Homotopy

end

/-!
## Compatible polynomial homotopies on a diagram

The face maps of the ambient rings just
rename variables. Consequently interpolation
commutes with all restrictions.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical

namespace SharpPeriods.Homotopy

variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {A B : Covering m K} (P : Generators A)
    [∀ i, Algebra ℂ (B.ring i)] [∀ i, IsScalarTower ℂ K (B.ring i)]
    (f g : Hom P.ambient B) (h : f.Agrees g) (t : ℝ)

def substitute (i : Index m) := interpolate (f.map i) (g.map i) t

theorem substitute_comm (i j : Index m) (k : Le i j) :
    (B.restrict i j k).comp (substitute P f g t i) = (substitute P f g t j).comp (P.polynomial i j k) := by
  refine MvPolynomial.algHom_ext fun a => ?_
  have he (u : Hom P.ambient B) :
      B.restrict i j k (u.map i (MvPolynomial.X a)) = u.map j (MvPolynomial.X (P.raise i j k a)) := by
    have hh := DFunLike.congr_fun (u.comm i j k) (MvPolynomial.X a)
    refine hh.trans ?_
    exact congrArg (u.map j) (MvPolynomial.rename_X _ _)
  have hs (b : B.ring i) : B.restrict i j k ((t:ℂ) • b) = (t:ℂ) • B.restrict i j k b :=
    ((B.restrict i j k).restrictScalars ℂ).toLinearMap.map_smul _ _
  simp only [AlgHom.comp_apply,substitute,Generators.polynomial,MvPolynomial.rename_X,interpolate_X,mix,
    map_add,hs,map_sub,he]

def changeAt : Hom P.ambient B where
  map := substitute P f g t
  comm := substitute_comm P f g t
  along i x hx := by
    have he := congruent (f.map i) (g.map i) t (h i) x
    change interpolate (f.map i) (g.map i) t x ∈ B.ideal i
    rw [← sub_add_cancel (interpolate (f.map i) (g.map i) t x) (f.map i x)]
    exact (B.ideal i).add_mem he (f.along i hx)

def deformation : Flow P.ambient B where
  point := changeAt P f g h
  varies i p := varies (f.map i) (g.map i) p

theorem left : (deformation P f g h).point 0 = f := Hom.ext (funext fun i => start (f.map i) (g.map i))

theorem right : (deformation P f g h).point 1 = g := Hom.ext (funext fun i => finish (f.map i) (g.map i))

include h in
theorem agree (k : ℕ) : f.induced k = g.induced k := by
  have hh := (deformation P f g h).induced k
  rwa [left,right,eq_comm] at hh

end SharpPeriods.Homotopy

end

/-!
## Functorial action through compatible polynomial embeddings

Maps and their composites can be lifted in any
way compatible with restriction. Maps equal on
the coordinate quotients induce the same map
of cohomology.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical

namespace SharpPeriods.Embeddings

variable {K : Type} [CommRing K] {m k : ℕ} {A B C D : Covering m K}

namespace Hom

theorem assoc (f : Hom A B) (g : Hom B C) (h : Hom C D) : (h.comp g).comp f = h.comp (g.comp f) := ext rfl

theorem closed_comp {f : Hom A B} {g : Hom B C} (hf : f.Closed) (hg : g.Closed) : (g.comp f).Closed := by
  intro i
  refine ⟨(hg i).1.comp (hf i).1,?_⟩
  rw [(hf i).2,(hg i).2]
  rfl

theorem closed_id : (id A).Closed := fun _ => ⟨Function.surjective_id,rfl⟩

theorem agree_left {f g : Hom A B} {u : Hom B C} (h : u.Closed) (he : (u.comp f).Agrees (u.comp g)) : f.Agrees g := by
  intro i x
  rw [(h i).2]
  change u.map i (f.map i x - g.map i x) ∈ C.ideal i
  rw [map_sub]
  exact he i x

theorem self (f : Hom A B) : f.Agrees f := by intro i x; simp

theorem common {f g : Hom A B} {u : Hom B C} (h : u.Closed) (he : u.comp f = u.comp g) : f.Agrees g := by
  apply agree_left h
  rw [he]
  exact self _

end Hom

namespace Generators

variable (P : Generators A) (Q : Generators B) (R : Generators C) (f : Hom A B) (g : Hom B C)

theorem lifts (u : Hom C B) (h : u.Closed) : u.comp (P.lift f u h) = f.comp P.π :=
  Hom.ext (funext fun i => P.section_π i f u h)

def lifted : Hom P.ambient Q.ambient := P.lift f Q.π Q.closed

theorem realizes : Q.π.comp (P.lifted Q f) = f.comp P.π := P.lifts ..

variable [Algebra ℂ K]

abbrev H (k : ℕ) := P.ambient.cochains.Cohomology k

def action (k : ℕ) : P.H k →ₗ[K] Q.H k := (P.lifted Q f).induced k

theorem of_lift (u : Hom P.ambient Q.ambient) (hu : Q.π.comp u = f.comp P.π) :
    u.induced k = P.action Q f k :=
  Homotopy.agree P u _ (Hom.common Q.closed (hu.trans (P.realizes Q f).symm)) k

theorem action_comp : P.action R (g.comp f) k = (Q.action R g k).comp (P.action Q f k) := by
  have he : R.π.comp ((Q.lifted R g).comp (P.lifted Q f)) = (g.comp f).comp P.π := by
    rw [← Hom.assoc,realizes,Hom.assoc,realizes,← Hom.assoc]
  exact (P.of_lift R _ _ he).symm.trans (Hom.comp_induced _ _ _)

theorem action_id : P.action P (Hom.id A) k = LinearMap.id :=
  (P.of_lift P _ (Hom.id _) (Hom.ext rfl)).symm.trans (Hom.id_induced k)

theorem action_agrees {h : Hom A B} (he : f.Agrees h) : P.action Q f k = P.action Q h k := by
  refine Homotopy.agree P _ _ (Hom.agree_left Q.closed ?_) k
  rw [realizes,realizes]
  exact fun i x => he i (P.π.map i x)

end Generators
end SharpPeriods.Embeddings

end

/-!
## Independence of the polynomial embedding

Replacing a coordinate algebra by its quotient
and pulling back the ideal leaves completed
cohomology in the polynomial diagrams unchanged.
This includes independent changes of generators.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.Cech SharpPeriods.AlgebraicPairs
open scoped Classical

namespace SharpPeriods.Embeddings.Generators

variable {K : Type} [CommRing K] {m k : ℕ} {A B : Covering m K}
    (P : Generators A) (Q : Generators B) (f : Hom A B) (h : f.Closed)

def back : Hom Q.ambient P.ambient := Q.lift (Hom.id B) (f.comp P.π) (Hom.closed_comp P.closed h)

theorem back_eq : (f.comp P.π).comp (P.back Q f h) = Q.π := Q.lifts ..

theorem left_back : ((P.back Q f h).comp (P.lifted Q f)).Agrees (Hom.id _) := by
  refine Hom.common (Hom.closed_comp P.closed h) ?_
  rw [← Hom.assoc,back_eq,realizes]
  rfl

theorem right_back : ((P.lifted Q f).comp (P.back Q f h)).Agrees (Hom.id _) := by
  refine Hom.common Q.closed ?_
  rw [← Hom.assoc,realizes,back_eq]
  rfl

variable [Algebra ℂ K]

def equivalence (k : ℕ) : P.H k ≃ₗ[K] Q.H k :=
  LinearEquiv.ofLinearMap (P.action Q f k) ((P.back Q f h).induced k) (by
    rw [action,← Hom.comp_induced,Homotopy.agree Q _ _ (P.right_back Q f h),Hom.id_induced]) (by
    rw [action,← Hom.comp_induced,Homotopy.agree P _ _ (P.left_back Q f h),Hom.id_induced])

def canonical (Q : Generators A) (k : ℕ) : P.H k ≃ₗ[K] Q.H k :=
  P.equivalence Q (Hom.id _) Hom.closed_id k

theorem canonical_coe (Q : Generators A) (k : ℕ) :
    (P.canonical Q k).toLinearMap = (P.change Q).induced k := rfl

theorem canonical_self : P.canonical P k = LinearEquiv.refl K _ :=
  LinearEquiv.ext (fun x => DFunLike.congr_fun (P.action_id (k := k)) x)

theorem canonical_comp (Q R : Generators A) : (P.canonical Q k).trans (Q.canonical R k) = P.canonical R k :=
  LinearEquiv.ext (fun x => DFunLike.congr_fun (P.action_comp Q R (Hom.id A) (Hom.id A) (k := k)).symm x)

theorem natural : (Q.π.induced k).comp (P.action Q f k) = (f.induced k).comp (P.π.induced k) := by
  rw [action,← Hom.comp_induced,realizes,Hom.comp_induced]

end SharpPeriods.Embeddings.Generators