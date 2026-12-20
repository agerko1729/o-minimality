module

public import PeriodPureAdjunction.Criterion

@[expose] public section

/-! # Adjunction under changes of the base and the fiber coordinate -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureAdjunction
open Polynomial PureCurve
variable {R S:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B:Generator ℂ R) (f:Polynomial R)

def sub (p:R→ₐ[ℂ] S) (w:S) : R[X]→ₐ[ℂ] S[X] :=
  ((aeval (C w*X):S[X]→ₐ[S] S[X]).restrictScalars ℂ).comp (mapAlgHom p)

theorem sub_C (p:R→ₐ[ℂ]S) (w:S) (r:R) : sub p w (C r)=C (p r):=by simp [sub]
theorem sub_X (p:R→ₐ[ℂ]S) (w:S) : sub p w X=C w*X:=by simp [sub]
theorem sub_one (p:R→ₐ[ℂ]S) : sub p 1=mapAlgHom p:=by
  apply AlgHom.ext
  intro z
  simp [sub]

def Change (g:S[X]) (p:R→ₐ[ℂ]S) (w k:S) := sub p w f=C k*g

namespace Change
variable {f} {g:S[X]} {p:R→ₐ[ℂ]S} {w k:S} (h:Change f g p w k)

include h in
theorem maps : I f≤RingHom.ker ((q g).comp (sub p w)).toRingHom := by
  rw [ideal_eq,Ideal.span_le]
  apply singleton_subset_iff.mpr
  change q g (sub p w f)=0
  rw [h,map_mul,q_f,mul_zero]

def map : A f→ₐ[ℂ] A g:=(q f).liftOfSurjective (onto f) _ h.maps

theorem move (t:R[X]) : h.map (q f t)=q g (sub p w t):=AlgHom.liftOfSurjective_apply _ _ _ _ _
theorem left (a:R) : h.map (c f a)=c g (p a):=by rw [←q_C,move,sub_C,q_C]
theorem right : h.map (y f)=c g w*y g:=by rw [←q_X,move,sub_X,map_mul,q_C,q_X]

variable (G:Generator ℂ S) (r:S) (e:∀a,G.D (p a)=r*p (B.D a))

include e in
theorem horizontal : c g k*fx G g = c g r*h.map (fx B f) + c g (G.D w)*y g*h.map (fy f) := by
  have a (t:R):dx G (sub p w (C t))=sub p w (C (B.D t)) • C r:=by
    rw [sub_C,sub_C,dx_C,e,map_mul,smul_eq_mul,mul_comm]
  have b:dx G (sub p w X)=C (G.D w)*X:=by
    rw [sub_X,Derivation.leibniz,dx_C,dx_X,smul_zero,zero_add,smul_eq_mul,mul_comm]
  have t:=chain B (dx G) (sub p w) _ _ a b f
  rw [h,Derivation.leibniz] at t
  have u:=congrArg (q g) t
  simp only [smul_eq_mul,map_add,map_mul,q_f,zero_mul,add_zero,q_C,q_X] at u
  simp only [fx,fy,move]
  linear_combination u

include B in
theorem vertical : c g k*fy g=c g w*h.map (fy f) := by
  have a (t:R):dy S (sub p w (C t))=sub p w (C (B.D t)) • (0:S[X]):=by
    rw [sub_C,dy_C,smul_zero]
  have b:dy S (sub p w X)=C w:=by
    rw [sub_X,Derivation.leibniz,dy_C,dy_X,smul_zero,add_zero,smul_eq_mul,mul_one]
  have t:=chain B (dy S) (sub p w) _ _ a b f
  rw [h,Derivation.leibniz,smul_zero,zero_add] at t
  have u:=congrArg (q g) t
  simp only [smul_eq_mul,map_add,map_mul,q_f,zero_mul,add_zero,q_C] at u
  simp only [fy,move]
  linear_combination u

include e in
theorem derivative (b:S) (hb:b*k=w*r) (hk:IsUnit k) (x:A f) :
    D G g (h.map x) = c g b * h.map (D B f x) := by
  have H:=horizontal B h G r e
  have V:=vertical B h
  have C':c g b*c g k=c g w*c g r:=by rw [←map_mul,←map_mul,hb]
  have yy:D G g (h.map (y f))= -c g b*h.map (fx B f):=by
    rw [right,Derivation.leibniz,D_y,D_c,smul_eq_mul,smul_eq_mul]
    apply (hk.map (c g)).mul_left_cancel
    linear_combination -c g w*H+y g*c g (G.D w)*V+h.map (fx B f)*C'
  let t:=h.map.comp (q f)
  have xx (a:R):D G g (t (C a))=t (C (B.D a)) • (c g b*h.map (fy f)) := by
    simp only [t,AlgHom.comp_apply,q_C,left,D_c,e,map_mul,smul_eq_mul]
    apply (hk.map (c g)).mul_left_cancel
    linear_combination c g (p (B.D a))*c g r*V-c g (p (B.D a))*h.map (fy f)*C'
  obtain ⟨a,rfl⟩:=onto f x
  have u:=chain B (D G g) t _ _ xx yy a
  simp only [t,AlgHom.comp_apply,smul_eq_mul] at u
  rw [u,derivative_eq,map_sub,map_mul,map_mul]
  ring

end Change
end SharpPeriods.PureAdjunction
