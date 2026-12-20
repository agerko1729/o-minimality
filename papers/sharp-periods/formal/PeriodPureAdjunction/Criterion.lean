module

public import PeriodPureAdjunction.Smooth

@[expose] public section

/-! # Necessity of the Jacobian criterion for a regular polynomial relation -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureAdjunction
open Polynomial PureCurve
variable {R S:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B:Generator ℂ R) (f:Polynomial R)

abbrev sectionMap (g:A f→ₐ[ℂ] Thick f) := (lift f).comp g=AlgHom.id ℂ (A f)

variable {f} {g:A f→ₐ[ℂ] Thick f} (h:sectionMap f g)

def errorMap (g:A f→ₐ[ℂ] Thick f) := (π f).toLinearMap - (g.comp (q f)).toLinearMap

include h in
theorem nil (x:R[X]) : lift f (errorMap g x)=0:=by
  change lift f (π f x-g (q f x))=0
  rw [map_sub,lift_val,show lift f (g (q f x))=q f x from DFunLike.congr_fun h _,sub_self]

def residual : Derivation ℂ R[X] (Thick f) :=
  Derivation.mk' (errorMap g) (by
    intro x y
    have e:=product f _ _ (nil h x) (nil h y)
    change (π f x-g (q f x))*(π f y-g (q f y))=0 at e
    simp only [Algebra.smul_def]
    change π f (x*y)-g (q f (x*y))=π f x*(π f y-g (q f y))+π f y*(π f x-g (q f x))
    rw [map_mul,map_mul,map_mul]
    linear_combination -e)

def base := ((residual h).compAlgebraMap R).liftKaehlerDifferential

theorem killed (w:DeRham.One ℂ R) : lift f (base h w)=0 := by
  induction w using DeRham.one_induction
  · rename_i r
    have e:base h (KaehlerDifferential.D ℂ R r)=residual h (C r):=
      DFunLike.congr_fun ((residual h).compAlgebraMap R).liftKaehlerDifferential_comp r
    rw [e];exact nil h _
  · simp
  · rename_i x y hx hy
    rw [map_add,map_add,hx,hy,add_zero]
  rename_i a x hx
  rw [map_smul,Algebra.smul_def,map_mul,hx,mul_zero]

theorem syzygy : π f f = π f (dx B f)*base h B.form + π f (dy R f)*residual h X := by
  have a (r:R) : residual h (C r)=C (B.D r) • base h B.form := by
    have e:base h (KaehlerDifferential.D ℂ R r)=residual h (C r):=
      DFunLike.congr_fun ((residual h).compAlgebraMap R).liftKaehlerDifferential_comp r
    rw [←e,B.expands,map_smul]
    exact (IsScalarTower.algebraMap_smul R[X] _ _).symm
  have e:=chain B (residual h) (AlgHom.id ℂ R[X]) (base h B.form) (residual h X) a rfl f
  simp only [AlgHom.id_apply,Algebra.smul_def] at e
  change π f f-g (q f f)=_ at e
  rw [q_f,map_zero,sub_zero] at e
  exact e

variable (f)

theorem necessary [Algebra.FormallySmooth ℂ R] [Algebra.FormallySmooth ℂ (A f)]
    (hf:IsLeftRegular f) : Regular B f := by
  have:=Algebra.FormallySmooth.comp ℂ R R[X]
  obtain ⟨g,h⟩:=(Algebra.FormallySmooth.iff_split_surjection (q f) (onto f)).mp inferInstance
  obtain ⟨u,hu⟩:=multiple f _ (killed h B.form)
  obtain ⟨v,hv⟩:=multiple f (residual h X) (nil h X)
  have t:=syzygy B h
  rw [hu,hv,map_mul,map_mul] at t
  let a:=u*dx B f+v*dy R f-1
  have e:π f (f*a)=0:=by
    simp only [a,map_mul,map_sub,map_add,map_one]
    linear_combination -t
  obtain ⟨b,hb⟩:=(zero_iff f _).mp e
  rw [pow_two,mul_assoc] at hb
  have v':q f a=0:=AdjoinRoot.mk_eq_zero.mpr ⟨b,hf hb⟩
  simp only [a,map_mul,map_sub,map_add,map_one,sub_eq_zero] at v'
  exact ⟨_,_,v'⟩

end SharpPeriods.PureAdjunction
