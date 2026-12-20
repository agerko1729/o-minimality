module

public import PeriodSpecializationMonodromy.Monodromy

@[expose] public section

/-!
# Unique mixed specialization data at each algebraic grade
-/

namespace SharpPeriods.SpecializationMonodromy

open Set Function SpecializationRelative SpecializationPiece SpecializationFlags

set_option autoImplicit false

noncomputable section

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {E : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered E.F depth) (t : Hodge.Decomposition.Graded E.identify B)
    {U : Op S} {g : Op.ring U} (A : KM (E.F.affine U) g) (a : ℚ)

structure Laws : Prop where
  graph : Good B U g A
  module : Grade A a
  flags : ∀ i p, induced A a (both B U i p) = W B A a i ⊓ H B A a p
  hodge : Antitone (H B A a) ∧ (∀ v,∃ p,v ∈ H B A a p) ∧ (∃ p,H B A a p = ⊥) ∧ ∀ p,(H B A a p).FG
  weight : Monotone (W B A a) ∧ W B A a 0=⊥ ∧ W B A a (Fin.last l)=⊤
  base : ∀ d i p, MapsTo ((connection A a).apply d) (W B A a i) (W B A a i) ∧
    MapsTo ((connection A a).apply d) (H B A a p) (H B A a (p-1))
  normal : ∀ p,MapsTo (X A a) (H B A a p) (H B A (a+1) p) ∧
    MapsTo (D A a) (H B A (a+1) p) (H B A a (p-1)) ∧ MapsTo (N A a) (H B A a p) (H B A a (p-1))
  positive : ∀ i p,0 < a → BijOn (X A a) (↑(W B A a i ⊓ H B A a p)) (↑(W B A (a+1) i ⊓ H B A (a+1) p))
  monodromy : ∀ c,Monotone c → RelativeMonodromy.Relative (N A a) (W B A a) c (M B A a c) ∧
    ∀ G,RelativeMonodromy.Relative (N A a) (W B A a) c G → G = M B A a c
  action : ∀ c k,invariant (connection A a) (M B A a c k) ∧
    MapsTo (X A a) (M B A a c k) (M B A (a+1) c k) ∧ MapsTo (D A a) (M B A (a+1) c k) (M B A a c k)
  compatible : ∀ i p c k,SpecializationFlags.Compatible (W B A a i) (H B A a p) (M B A a c k)

include t in
theorem laws : Laws B A a where
  graph := filtered B U g A t
  module := grade A a (SpecializationSheaf.uniform A)
  flags := simultaneous B t A a
  hodge := ⟨decreasing B A a,full B t A a,ends B t A a,finite B t A a⟩
  weight := ⟨increasing B A a,first B t A a,last B t A a⟩
  base d i p := ⟨field_weight B t A a i d,hodge_field B t A a p d⟩
  normal p := ⟨hodge_X B t A a p,hodge_D B t A a p,hodge_N B t A a p⟩
  positive := positive B t A a
  monodromy c hc := ⟨relative B t A a c hc,unique B t A a c hc⟩
  action c k := ⟨horizontal B t A a c k,x B t A a c k,d B t A a c k⟩
  compatible := compatible B t A a

structure Claims : Prop where
  flags : SpecializationFlags.Claims
  modules : SpecializationPiece.Claims
  filtrations : RelativeMonodromy.Claims
  relative : ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {E : Image P} {l : ℕ}
    {depth : Fin l → ℕ} (B : Bifiltered E.F depth) (_ : Hodge.Decomposition.Graded E.identify B)
    (U : Op S) (g : Op.ring U) (A : KM (E.F.affine U) g) (a : ℚ), Laws B A a

theorem verified : Claims :=
  ⟨SpecializationFlags.verified,SpecializationPiece.verified,RelativeMonodromy.verified,fun B t _ _ => laws B t⟩

end
end SharpPeriods.SpecializationMonodromy
