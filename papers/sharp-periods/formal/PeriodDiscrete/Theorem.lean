module

public import Mathlib.RingTheory.Etale.Field
public import PeriodAlgebraicBundleSheet.Coordinates

@[expose] public section

/-!
# Comparison on zero-dimensional affine sheets
-/

namespace SharpPeriods.Discrete

open Set Function AlgebraicBundleLine AlgebraicBundleSheet

set_option autoImplicit false

noncomputable section

/-!
## Functions on a zero-dimensional affine sheet
-/

section iSpectrum

open Algebra.FormallyEtale
open scoped AffineRings

variable {R I : Type} [CommRing R] [Algebra ℂ R] [Fintype I] [IsEmpty I] (X : Sheet ℂ R I)
include X

theorem unramified : Algebra.FormallyUnramified ℂ R :=
  ⟨X.frame.basis.injective.subsingleton⟩

theorem etale : Algebra.FormallyEtale ℂ R := by
  have := unramified X
  have := X.finiteType
  exact of_formallyUnramified_of_field ℂ R

def functions : R ≃ₐ[ℂ] (PrimeSpectrum R → ℂ) :=
  have := X.finiteType
  have := etale X
  equivPiOfIsSepClosed ℂ R

def point (p : PrimeSpectrum R) : Pt R :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (functions X).toAlgHom

def prime (x : Pt R) := PrimeSpectrum.comap x.toRingHom (⟨⊥,inferInstance⟩ : PrimeSpectrum ℂ)

theorem point_prime (x : Pt R) : point X (prime x) = x := by
  have := X.finiteType
  have := etale X
  apply AlgHom.ext
  intro a
  exact (equivPiOfIsSepClosed_comap x a _).trans (equivPiOfIsSepClosed_self_apply _ _)

theorem finite : Finite (Pt R) := by
  have := X.finiteType
  have := unramified X
  have := Algebra.FormallyUnramified.finite_of_free ℂ R
  have : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  exact Finite.of_injective prime (LeftInverse.injective (point_prime X))

theorem evaluation : Bijective (fun (a : R) (x : Pt R) => x a) := by
  constructor
  · intro a b h
    exact (functions X).injective (funext fun p => congrFun h (point X p))
  · intro v
    obtain ⟨a,ha⟩ := (functions X).surjective (v ∘ point X)
    refine ⟨a,funext fun x => ?_⟩
    have he : point X (prime x) a = v (point X (prime x)) := congrFun ha (prime x)
    rwa [point_prime] at he

end iSpectrum

/-!
## Constant simplices and the signed differential
-/

section iSimplex

open Cochains Cycles.Chains Stokes.Description SharpLN.LN
variable {Y : Type} [TopologicalSpace Y] {m : ℕ} (f : C(Y,RealSpace m))

def simplex (k : ℕ) (x : Y) : (active f univ).pick k := by
  refine ⟨ContinuousMap.const _ x,fun _ => mem_univ _,Stokes.tame_of_defined ?_⟩
  constructor
  intro l u v hu hv
  refine ((Stokes.std_described hu).both (hv.eqv (fun i => Poly.const (f x i)))).of_iff fun z => ?_
  exact ⟨fun ⟨a,b⟩ => let ⟨t,ht⟩ := Stokes.coord_exists _ a; ⟨t,ht,b⟩,
    fun ⟨t,ht,b⟩ => ⟨ht.symm ▸ Stokes.coord_mem t,b⟩⟩

theorem constant [TotallyDisconnectedSpace Y] (k : ℕ) (s : (active f univ).pick k) :
    s = simplex f k (s.val (center k)) :=
  Subtype.ext (ContinuousMap.ext fun x => (isPreconnected_range s.val.continuous).subsingleton
    (mem_range_self x) (mem_range_self (center k)))

theorem signed (v : (active f univ).Cochain) (k : ℕ) (x : Y) :
    (active f univ).d v (k+1) (simplex f (k+1) x) =
      (∑ i : Fin (k+2), sign i) * v k (simplex f k x) := by
  rw [Finset.sum_mul]
  rfl

theorem cancel (n : ℕ) : (∑ i : Fin (n+1), sign i) + ∑ i : Fin n, sign i = 1 := by
  rw [Fin.sum_univ_succ]
  simp [sign,pow_succ]

theorem exact [TotallyDisconnectedSpace Y] (v : (active f univ).total.Z) :
    (active f univ).total.cls v = 0 ↔ ∀ x, v.val 0 (simplex f 0 x) = 0 := by
  rw [(active f univ).total.exact]
  constructor
  · rintro ⟨w,hw⟩ x
    rw [← hw]
    rfl
  · intro h
    let w : (active f univ).Cochain := fun k σ => v.val (k+1) (simplex f (k+1) (σ.val (center k)))
    refine ⟨w,?_⟩
    funext k σ
    obtain ⟨x,rfl⟩ : ∃ x, σ = simplex f k x := ⟨_,constant f k σ⟩
    cases k with
    | zero => exact (h x).symm
    | succ k =>
      have hz : (active f univ).d v.val (k+2) (simplex f (k+2) x) = 0 :=
        congrFun (congrFun v.prop (k+2)) _
      rw [signed] at hz
      change (active f univ).d w (k+1) (simplex f (k+1) x) = _
      rw [signed]
      change (∑ i : Fin (k+2), sign i) * v.val (k+1) (simplex f (k+1) x) = _
      rw [← zero_add ((∑ i : Fin (k+2), sign i) * _),← hz,← add_mul,cancel,one_mul]

end iSimplex

/-!
## Comparison on zero-dimensional affine sheets
-/

section iCompare

open Cochains AlgebraicBundleForms
open scoped AffineRings

variable {R I : Type} [CommRing R] [Algebra ℂ R] [IsEmpty I]

def form (r : R) : Alt.Space I R := ⟨fun _ => r,fun _ _ i => isEmptyElim i⟩

omit [Algebra ℂ R] in
theorem zero_form (v : Alt.Space I R) (h : v.val [] = 0) : v = 0 := by
  apply Subtype.ext
  funext l
  cases l with
  | nil => exact h
  | cons i _ => exact isEmptyElim i

variable (X : Sheet ℂ R I) (E : Emb R)

theorem closed (v : (Forms.total X.frame).E) : v ∈ (Forms.total X.frame).Z :=
  zero_form ((Forms.total X.frame).d v) rfl

variable (L : Map (Forms.total X.frame) (cochains E univ))

def Evaluates : Prop :=
  ∀ (v : Alt.Space I R) x, L.f v 0 (simplex (frame E).map 0 x) = x (v.val [])

theorem comparison [Fintype I] (h : Evaluates X E L) : Bijective L.h := by
  have := finite X
  have := (frame E).embedding.t2Space
  have : DiscreteTopology (Pt R) := inferInstance
  let f := (frame E).map
  constructor
  · refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
    intro x hx
    obtain ⟨v,rfl⟩ := (Forms.total X.frame).onto x
    have hz := (Discrete.exact f (L.z v)).mp hx
    let w : Alt.Space I R := v.val
    have he : w.val [] = 0 := (evaluation X).1 (funext fun x => (h w x).symm.trans ((hz x).trans (map_zero x).symm))
    have hv : v = 0 := Subtype.ext (zero_form w he)
    rw [hv,map_zero]
    exact Submodule.zero_mem _
  · intro x
    obtain ⟨v,rfl⟩ := (cochains E univ).onto x
    obtain ⟨r,hr⟩ := (evaluation X).2 (fun x => v.val 0 (simplex f 0 x))
    let w : (Forms.total X.frame).Z := ⟨form r,closed X _⟩
    refine ⟨(Forms.total X.frame).cls w,?_⟩
    rw [Map.cls,← sub_eq_zero,← map_sub]
    exact (Discrete.exact f (L.z w - v)).mpr fun x => sub_eq_zero.mpr ((h (form r) x).trans (congrFun hr x))

def Claims : Prop := ∀ (R I : Type) [CommRing R] [Algebra ℂ R] [Fintype I] [IsEmpty I]
  (X : Sheet ℂ R I), Bijective (fun (a : R) (x : Pt R) => x a) ∧
    ∀ (E : Emb R) (L : Map (Forms.total X.frame) (cochains E univ)), Evaluates X E L → Bijective L.h

theorem verified : Claims := fun _ _ _ _ _ _ X => ⟨evaluation X,fun E L => comparison X E L⟩

end iCompare

end
end SharpPeriods.Discrete
