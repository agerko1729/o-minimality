module

public import PeriodSaitoExact.Ranks

@[expose] public section

/-!
# Boundary data with the total Hodge degree fixed by the original weights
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


structure Data (L : Set V) where
  full : Hodge.Full L
  W : Flag ℂ V
  F : Flag ℂ V
  N : End ℂ V
  bounded : Bounded W
  defined : ∀ k,Rational L (W k)
  reverse : Bounded (reverse F)
  balance : weight W ⊤+2*weight (FiltrationDegree.reverse F) ⊤=0

variable (S : Data L) (T : Data K)
structure Limit (Z : Mixed L) : Prop where
  hodge : Z.F=S.F
  relative : Relative S.N S.W Z.W
  steps : ∀ k,(ofMixed Z).Sub (S.W k)

structure Maps : Prop where
  rational : RationalMap f L K
  log : ∀ v,f (S.N v)=T.N (f v)
  weight : ∀ k,MapsTo f (S.W k) (T.W k)
  hodge : ∀ p,MapsTo f (S.F p) (T.F p)

variable {f S T}
theorem Maps.defined (h : Maps f S T) : Rational K f.range := by
  obtain ⟨k,t⟩ := S.bounded.last
  have j := h.rational.push (S.defined k)
  rwa [t,Submodule.map_top] at j

theorem Maps.range (h : Maps f S T) : MapsTo T.N f.range f.range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨_,h.log x⟩

theorem Maps.kernel (h : Maps f S T) : MapsTo S.N f.ker f.ker := by
  intro x hx
  change f (S.N x)=0
  rw [h.log,LinearMap.mem_ker.mp hx,map_zero]

variable [FiniteDimensional ℂ V]
theorem Inherits.equal {Z : Mixed L} {A : Submodule ℂ V} (x : Limit S Z) (j : Inherits S.N S.W Z A)
    (q : Rational L A) : weight S.W A+2*weight (reverse S.F) A=0 := by
  rw [←x.hodge,j.2.2]
  exact (FiltrationDegree.verified.rational Z A q).2.mp j.2.1


end SharpPeriods.SaitoExact
