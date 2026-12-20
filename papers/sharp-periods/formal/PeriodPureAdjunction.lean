module

public import PeriodPureAdjunction.Change

@[expose] public section

/-! # The Jacobian criterion and adjunction for a hypersurface over a curve -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureAdjunction
open Polynomial PureCurve
variable {R S:Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B:Generator ℂ R) (f:Polynomial R)

theorem criterion [Algebra.Smooth ℂ R] (hf:IsLeftRegular f) : Algebra.Smooth ℂ (A f) ↔ Regular B f :=
  ⟨fun _=>necessary B f hf,smooth B f⟩

namespace Change
variable {f} {g:S[X]} {p:R→ₐ[ℂ]S} {w k:S} (h:Change f g p w k)
    (G:Generator ℂ S) (r:S) (e:∀a,G.D (p a)=r*p (B.D a))

include h e in
theorem regular (hw:IsUnit w) (hr:IsUnit r) (hf:Regular B f) : Regular G g := by
  obtain ⟨a,b,eq⟩:=hf
  have t:=congrArg h.map eq
  rw [map_add,map_mul,map_mul,map_one] at t
  have H:=horizontal B h G r e
  have V:=vertical B h
  let u:=c g k*c g w*h.map a
  let v:=c g k*(c g r*h.map b-c g (G.D w)*y g*h.map a)
  have a':u*fx G g+v*fy g=c g r*c g w:=by
    dsimp only [u,v]
    linear_combination c g w * h.map a * H + (c g r*h.map b-c g (G.D w)*y g*h.map a)*V+c g r*c g w*t
  obtain ⟨z,hz⟩:=((hr.map (c g)).mul (hw.map (c g))).exists_left_inv
  exact ⟨z*u,z*v,by rw [mul_assoc z u,mul_assoc z v,←mul_add,a',hz]⟩

include e in
theorem forms (b:S) (hb:b*k=w*r) (hk:IsUnit k) (hf:Regular B f) (hg:Regular G g) (z:DeRham.Omega ℂ (A f) 1) :
    (gen G g hg).coeff (DeRham.pull h.map 1 z)=c g b*h.map ((gen B f hf).coeff z) := by
  apply Generator.transition
  rw [gen_eq,gen_eq]
  exact derivative B h G r e b hb hk

end Change

structure Claims : Prop where
  jacobian : ∀ {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.Smooth ℂ R] (B : Generator ℂ R)
    (f : R[X]), IsLeftRegular f → (Algebra.Smooth ℂ (A f) ↔ Regular B f)
  generator : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (B : Generator ℂ R) (f : R[X]) (h : Regular B f),
    (gen B f h).D = D B f ∧ ∀ n, 1 < n → Subsingleton (DeRham.Omega ℂ (A f) n)
  pullback : ∀ {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (B : Generator ℂ R) (G : Generator ℂ S) (f : R[X]) (g : S[X]) (p : R→ₐ[ℂ]S)
    (w k r b : S) (h : Change f g p w k), IsUnit w → IsUnit r → IsUnit k → b*k=w*r →
    (∀a,G.D (p a)=r*p (B.D a)) → ∀(hf : Regular B f),
    ∃hg : Regular G g, ∀z,(gen G g hg).coeff (DeRham.pull h.map 1 z)=c g b*h.map ((gen B f hf).coeff z)

theorem verified : Claims where
  jacobian B f := criterion B f
  generator B f h := ⟨gen_eq B f h,fun _ t=>(gen B f h).vanishes t⟩
  pullback B G _ _ _ _ _ r b h hw hr hk hb e hf :=
    ⟨Change.regular B h G r e hw hr hf,Change.forms B h G r e b hb hk hf _⟩

end SharpPeriods.PureAdjunction
