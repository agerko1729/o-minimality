module

public import PeriodMonodromyDegree.Theorem
public import PeriodDeligneEquations

@[expose] public section

/-!
# Rational maps respect integral real structures on images and inverse images
-/

noncomputable section

namespace SharpPeriods.SaitoExact

open Set Function Module DeligneGeometry
open KashiwaraGlue (Flag Relative Bounded)
open KashiwaraNumbers (dim)
open MonodromyDegree (Inherits)
open FiltrationDegree (rank weight reverse degree Ends mono equality bounded)
open MixedSubobjects (ofMixed)
open RationalHodge (Rational fractions)
open scoped Classical
set_option autoImplicit false
variable {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
variable {L : Set V} {K : Set E} (f : V →ₗ[ℂ] E)


def RationalMap (L : Set V) (K : Set E) := MapsTo f L (fractions K)
def push (W : Flag ℂ V) (k : ℤ) := (W k).map f
def pull (M : Flag ℂ E) (k : ℤ) := (M k).comap f

variable {f} (p : RationalMap f L K) (s : Hodge.Full L) (t : Hodge.Full K)
include p
theorem RationalMap.push {A : Submodule ℂ V} (v : Rational L A) : Rational K (A.map f) :=
  (RationalHodge.rational_iff _ _).mpr (DeligneRational.rational_map v p)

include s t
theorem RationalMap.ker : Rational L f.ker := DeligneEquations.verified.kernel s t f p

theorem RationalMap.pull {A : Submodule ℂ E} (v : Rational K A) : Rational L (A.comap f) := by
  have h : RationalMap (A.mkQ.comp f) L (A.mkQ '' K) := by
    intro x hx
    rw [RationalHodge.frac_image]
    exact ⟨_,p hx,rfl⟩
  have j := h.ker s (RationalHodge.quotient t A v).2
  rwa [LinearMap.ker_comp,Submodule.ker_mkQ] at j

open RationalHodge (conjugate)
theorem RationalMap.bar_pull (A : Submodule ℂ E) :
    (A.comap f).comap (conjugate s)=(A.comap (conjugate t)).comap f := by
  ext v
  change f (conjugate s v)∈A ↔ conjugate t (f v)∈A
  rw [RationalHodge.natural s t f p]

theorem RationalMap.bar_push (A : Submodule ℂ V) :
    (A.map f).comap (conjugate t)=(A.comap (conjugate s)).map f := by
  apply le_antisymm
  · rintro v ⟨x,hx,e⟩
    exact ⟨conjugate s x,by change conjugate s (conjugate s x)∈A;rwa [RationalHodge.involution],
      by rw [←RationalHodge.natural s t f p,e,RationalHodge.involution]⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,hx,(RationalHodge.natural s t f p _).symm⟩


end SharpPeriods.SaitoExact
