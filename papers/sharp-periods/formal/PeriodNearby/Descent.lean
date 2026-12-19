module

public import PeriodNearby.Covers
public import PeriodEtale.Unrestricted

@[expose] public section

/-!
# Restriction of scalars with a regular singular realization on a principal open
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice Set Filter Descent SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential Matrix MvPolynomial

open Converse (Def)
open Stokes.Description

variable {n a l r k v : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r}
  {W : Set (RealSpace (Descent.size k n a))} {Q : Fin v → Fin r → Fraction (n+a)}
  {f : RealSpace k → Space v} {P : CPoly n} {C : Ordinary.Numerators n l}

theorem embedded {B : Ordinary n l} (H : Descent.Embedding A Y B)
    (h : B.OnPrincipal P C) (cov : Covers B P) (hW : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part)
    (hb : ∀ x ∈ W, eval (A.u (Grid.join x)) P ≠ 0) (hc : Single A Y W Q f) :
    Def Leaves (Descent.graph W f) :=
  cart_outputs cov hW (fun i => A.eqs (i.castAdd a)) hb
    (Bundle.pull_def H.change_scalar (Def.signs Leaves (pairing_test Q).choose_spec))
    (H.continued hm (fun _ hx => h.into (hb _ hx)) hc.continued)

open Horizontal.Principal

variable {L : Type} [Field L] [Algebra (FunctionField n) L] [Module.Finite (FunctionField n) L]
  {H : Calculus L (Fin n)} {G : Generic H A} {M : Type*} [AddCommGroup M] [Module L M]
  [Module (FunctionField n) M] [IsScalarTower (FunctionField n) L M]
  {B : Connection H M} {F : Basis L M r} {E : Basis (FunctionField n) M l}
  (T : ∀ i, Entries G (B.matrix F i))
  (R : Realization (B.restrict G.liftDeriv) E P C)

include R in
theorem principal_graphs (g : G.Generates) (h : Continuation.Regular P C) :
    PrincipalGraphs A (actual T) := by
  obtain ⟨u,hu,hw⟩ := G.generically_regular g (rows E F)
  obtain ⟨v,hv,hz⟩ := G.generically_regular g (back E F)
  obtain ⟨Q,hQ,hk⟩ := hw.both hz
  let p := P*Q
  have ho := locus_open A p
  have hh {x} (hx : x ∈ (A.cut _ ho).part) : eval (A.u x) P ≠ 0 ∧ eval (A.u x) Q ≠ 0 := by
    have he := (Affine.cut_part.mp hx).2
    change eval (A.u x) (P*Q) ≠ 0 at he
    rwa [map_mul,mul_ne_zero_iff] at he
  let Z : Descent.Algebraic (G.cut ho) B E F :=
    ⟨fun i => (T i).cut ho,⟨u,fun _ hx => (hk _ (Affine.cut_part.mp hx).1 (hh hx).2).1,hu⟩,
      ⟨v,fun _ hx => (hk _ (Affine.cut_part.mp hx).1 (hh hx).2).2,hv⟩⟩
  let D := Z.embedding R (fun _ hx => (hh hx).1)
  refine ⟨p,mul_ne_zero R.nonzero hQ,fun _ _ W _ _ hW hm hb hc => ?_⟩
  have hu : MapsTo Grid.join W (A.cut _ ho).part :=
    fun _ hx => Affine.cut_part.mpr ⟨hm hx,hb _ hx⟩
  exact embedded D R.onPrincipal (covers R.nonzero R.onPrincipal h) hW hu
    (fun _ hx => (hh (hu hx)).1) (hc.cut ho)

include R in
theorem unrestricted (g : G.Generates) (hs : Described (· ∈ Etale.base A 0))
    (h : Continuation.Regular P C) : GraphsOn A (actual T) 1 :=
  Etale.unrestricted (Descent.regular T) hs (principal_graphs T R g h)

end SharpPeriods.Nearby
