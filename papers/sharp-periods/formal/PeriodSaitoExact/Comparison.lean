module

public import PeriodSaitoExact.Strict

@[expose] public section

/-!
# Morphisms are strict jointly in the original, relative and Hodge filtrations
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
variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ E]
variable {f} {S : Data L} {T : Data K} (h : Maps f S T)
  {Y : Mixed K} {Z : Mixed L}
include h


omit h in
structure Comparison (f : V →ₗ[ℂ] E) (S : Data L) (T : Data K) (Z : Mixed L) (Y : Mixed K) : Prop where
  morphism : Z.Maps Y f
  kernel : Inherits S.N S.W Z f.ker
  image : Inherits T.N T.W Y f.range
  original : Strict f S.W T.W
  joint : ∀ (i k p : ℤ) (s : Bool),
    (Z.flags.flag s p⊓(Z.W k⊓S.W i)).map f=Y.flags.flag s p⊓(Y.W k⊓(T.W i⊓f.range))

theorem comparison (z : Limit S Z) (y : Limit T Y) : Comparison f S T Z Y := by
  have a := natural h z y
  have d := MixedSubobjects.mixed a
  have g := strict_iff f S.bounded T.bounded h.weight
  have q := (strict_iff f (ofMixed Z).bounded (ofMixed Y).bounded a.weight).2.mp (fun i => (a.strict i).2)
  change weight Z.W f.ker+weight Y.W f.range=weight Z.W ⊤ at q
  rw [z.total] at q
  have v := MonodromyDegree.verified.degree z.relative h.kernel
  have t := MonodromyDegree.verified.degree y.relative h.range
  have k : weight S.W f.ker=weight Z.W f.ker := by omega
  have u : weight T.W f.range=weight Y.W f.range := by omega
  have b := g.2.mpr (by rw [k,u,q])
  refine ⟨a,⟨v.2 k.le,d.kernel,k⟩,⟨t.2 u.le,?_,u⟩,b,fun i j p s => ?_⟩
  · rw [←Submodule.map_top];exact d.map (ofMixed Z).top
  have j' := d.joint (MixedSubobjects.finite Z) (z.steps i) j s p
  rw [b,mul_zero,sub_zero,sub_zero] at j'
  exact j'


end SharpPeriods.SaitoExact
