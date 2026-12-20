module

public import PeriodBoundaryAffine.Fiber

@[expose] public section

/-!
# Lying over for reduced supports
-/

namespace SharpPeriods.BoundaryAffine

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Finite algebraic normalization and separation data
-/

section d41data

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable {A R B}(I:Ideal R){n m:ℕ}{P:Poles B n}(M:Marks P m)(u:T A R B →ₐ[B]P.Ring)
abbrev h:=u.restrictScalars ℂ
abbrev k: R→ₐ[ℂ]P.Ring:=(h u).comp (right A R B)
abbrev collision (i j:Fin (m+1)):=∀v,M.eval (u v) i=M.eval (u v) j
abbrev marked (i:Fin (m+1)):=∀v∈I,M.eval (k u v) i=0

structure Data where
  finite:u.toRingHom.Finite
  nil:RingHom.ker u≤(⊥:Ideal (T A R B)).radical
  c:T A R B
  conductor:∀v,∃b,u b=u c*v
  small:∃v∈I,k u v ∣ u c
  divides:MarkedScheme.polynomial M ∣ u c
  power:∃d:ℕ,u c ∣ MarkedScheme.polynomial M ^ d
  separates:∀i j,collision M u i j ∨ ∃v,IsUnit (M.eval (u v) i-M.eval (u v) j)
  tests:∀i,marked I M u i ∨ ∃v∈I,IsUnit (M.eval (k u v) i)

variable {I M u}(D:Data I M u)
open BoundaryFamily (Mark)
namespace Data
theorem hits (z:Pt P.Ring):atPt z (u D.c)=0 ↔ ∃i,Mark M z i:=by
  rw [←BoundaryFamily.hits]
  constructor
  · intro hz
    obtain ⟨d,hd⟩:=D.power
    have he:=map_dvd (atPt z) hd
    rw [hz,map_pow,zero_dvd_iff] at he
    exact eq_zero_of_pow_eq_zero he
  intro hz
  have he:=map_dvd (atPt z) D.divides
  rw [hz,zero_dvd_iff] at he
  exact he

variable (x y:Pt P.Ring)
include D in
theorem identical (he:base P x=base P y){i j:Fin (m+1)}(hx:Mark M x i)(hy:Mark M y j):
    along (specMap (h u)) x=along (specMap (h u)) y ↔ collision M u i j:=by
  have eqn (z:Pt P.Ring)(v:T A R B):atPt (along (specMap (h u)) z) v=atPt z (u v):=by
    rw [MarkedScheme.along];rfl
  constructor
  · intro h'
    rcases D.separates i j with a|⟨v,hv⟩
    · exact a
    have hn:=(hv.map (atPt (base P x))).ne_zero
    rw [map_sub,←BoundaryFamily.marked _ _ hx,he,←BoundaryFamily.marked _ _ hy,←eqn,←eqn,h',sub_self] at hn
    exact (hn rfl).elim
  intro h'
  apply (Schemes.affineHomeo _).symm.injective
  apply AlgHom.ext
  intro v
  change atPt (along (specMap (h u)) x) v=atPt (along (specMap (h u)) y) v
  rw [eqn,eqn,BoundaryFamily.marked _ _ hx,BoundaryFamily.marked _ _ hy,he,h']

include D in
theorem same (e:base P x=base P y):
    along (specMap (h u)) x=along (specMap (h u)) y ↔
      x=y ∨ ∃i j,Mark M x i ∧ Mark M y j ∧ collision M u i j:=by
  constructor
  · intro p
    have q (v:T A R B): atPt x (u v)=atPt y (u v):=by
      have b:=congrArg (fun t=>atPt t v) p
      rw [MarkedScheme.along,MarkedScheme.along] at b
      exact b
    by_cases hz:atPt x (u D.c)=0
    · obtain ⟨i,hi⟩:=(D.hits _).mp hz
      obtain ⟨j,hj⟩:=(D.hits _).mp ((q D.c).symm.trans hz)
      exact .inr ⟨i,j,hi,hj,(D.identical _ _ e hi hj).mp p⟩
    obtain ⟨b,hb⟩:=D.conductor P.t
    have ha:=q b
    rw [hb,map_mul,map_mul,←q D.c] at ha
    exact .inl (MarkedScheme.unique P e (mul_left_cancel₀ hz ha))
  rintro (rfl|⟨i,j,hx,hy,h⟩)
  · rfl
  exact (D.identical _ _ e hx hy).mpr h

include D in
theorem picks:along (specMap (k u)) x ∈ range (along (Schemes.cut I)) ↔
    ∃i,Mark M x i ∧ marked I M u i:=by
  have h: along (specMap (k u)) x=specMap ((atPt x).comp (k u)):=by
    rw [Schemes.spec_comp (atPt x) (k u),show specMap (atPt x)=x from (Schemes.affineHomeo _).apply_symm_apply x];rfl
  rw [h]
  change specMap _∈DeligneModification.mark _ ↔ _
  rw [DeligneNormalization.cut_iff]
  constructor
  · intro e
    obtain ⟨v,hv,ha⟩:=D.small
    have b:=map_dvd (atPt x) ha
    rw [show atPt x (k u v)=0 from e hv, zero_dvd_iff] at b
    obtain ⟨i,hi⟩:=(D.hits _).mp b
    refine ⟨i,hi,?_⟩
    rcases D.tests i with a|⟨w,hw,he⟩
    · exact a
    exact ((he.map (atPt (base P x))).ne_zero ((BoundaryFamily.marked _ _ hi _).symm.trans (e hw))).elim
  rintro ⟨i,hi,h'⟩ v hv
  change atPt x (k u v)=0
  rw [BoundaryFamily.marked _ _ hi,h' v hv,map_zero]
end Data

end d41data

/-!
## Lying over for reduced supports
-/

section d41lies

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
variable (A R B:Type)[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
theorem lying {C D:Type}[CommRing C][CommRing D][Algebra ℂ C][Algebra ℂ D]
    [Algebra.FiniteType ℂ D](f:C→ₐ[ℂ]D)(hi:RingHom.ker f ≤ (⊥:Ideal C).radical)(h:f.toRingHom.Finite) :
    Surjective (along (specMap f)):=by
  let _:=f.toRingHom.toAlgebra
  let _ : Module.Finite C D:=h
  intro x
  obtain ⟨g,rfl⟩:=(Schemes.affineHomeo C).surjective x
  let J:=RingHom.ker g
  let _ : J.IsPrime:=RingHom.ker_isPrime g
  obtain ⟨Q,_,hQ,eQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal D)
    (show Ideal.under C (⊥ : Ideal D) ≤ J from fun r hr =>
      ((Ideal.radical_mono (show (⊥:Ideal C)≤J from bot_le)).trans (Ideal.IsPrime.radical (inferInstance:J.IsPrime)).le) (hi hr))
  obtain ⟨K,hK,s⟩:=Q.exists_le_maximal hQ.ne_top
  obtain ⟨v,hv⟩:=AlgebraicBundleFree.complex_quotient K
  have zero {r:C}(hr:g r=0) : v (f r)=0 := by
    change f r∈RingHom.ker v
    rw [hv]
    apply s
    change r∈Ideal.under C Q
    rw [eQ];exact hr
  have he:v.comp f=g:=by
    apply AlgHom.ext
    intro r
    have a:=zero (r:=r-algebraMap ℂ C (g r)) (by rw [map_sub,g.commutes];exact sub_self _)
    rw [map_sub,map_sub,f.commutes,v.commutes] at a
    exact sub_eq_zero.mp a
  exact ⟨specMap v,(Schemes.spec_comp v f).symm.trans (congrArg specMap he)⟩


theorem bijective {X Y:Schemes.Space}(h:X⟶Y)[IsIso h.left]:Bijective (along h):=by
  have :IsIso h:=by
    have :IsIso ((Over.forget _).map h):=(inferInstance:IsIso h.left)
    exact isIso_of_reflects_iso h (Over.forget _)
  exact ⟨fun _ _ he=>(cancel_mono h).mp he,fun y=>⟨y≫inv h,by dsimp [along];simp⟩⟩

theorem relative {X Y S V:Schemes.Space}(p:X⟶S)(i:Y⟶X)(f:V⟶S)(x:Point (Schemes.pull p f)):
    x∈range (along (pullMap p f i)) ↔ along (pr₁ p f) x∈range (along i):=
  (Schemes.geometric p i f).relative (along (pr₂ p f) x) x rfl

end d41lies

end
end SharpPeriods.BoundaryAffine
