module

public import PeriodDescent.Inverse

@[expose] public section

/-!
# Single-valued period branches and algebraic pairings
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Intertwining two horizontal equations on a smooth stratum
-/

section Embedding

open SharpLN.LN Boxes AlgebraicChart Horizontal Matrix Exponential Continuation

variable {n a r l : ℕ} (A : Affine n a) (Y : LocalCoeffs n a r) (B : Ordinary n l)

def derivative (T : Space (n+a) → Rect l r) (i : Fin n) (x : Space (n+a)) : Rect l r :=
  fun j k => partialAt A (fun t => T t j k) i x

/-- A map of connections from a locally embedded stratum
to an ordinary equation in its étale parameters. -/
structure Embedding where
  rows : Space (n+a) → Rect l r
  recover : Fin r → Fin l → Fraction (n+a)
  regular : ∀ x ∈ A.part, ∀ j k, (recover j k).regular x
  inverse : ∀ x ∈ A.part, values recover x * rows x = 1
  analytic : ∀ j k, AnalyticOnNhd ℂ (fun x => rows x j k) A.part
  rule : ∀ x ∈ A.part, ∀ i, derivative A rows i x + rows x * Y i x = lifted A B i x * rows x

namespace Embedding

variable {A Y B} (E : Embedding A Y B) {U : Set (Space (n+a))} {X : Space (n+a) → Horizontal.Vector r}

def apply (x : Space (n+a)) (w : Horizontal.Vector r) := E.rows x *ᵥ w

theorem recover_apply {x : Space (n+a)} (hx : x ∈ A.part) (w : Horizontal.Vector r) :
    values E.recover x *ᵥ E.apply x w = w := by
  rw [apply,mulVec_mulVec,E.inverse x hx,one_mulVec]

theorem solves (h : Solves A Y U X) : Solves A (lifted A B) U (fun x => E.apply x (X x)) := by
  constructor
  · intro t x hx
    simp only [apply,mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun j _ => (E.analytic t j x hx.1).mul (h.1 j x hx)
  intro x hx i j
  have h' : partialAt A (fun t => E.apply t (X t) j) i x =
      (derivative A E.rows i x *ᵥ X x) j + (E.rows x *ᵥ (Y i x *ᵥ X x)) j := by
    let f := fun k w => E.rows w j k
    let g := fun k w => X w k
    have hf (k) : DifferentiableAt ℂ (f k) x := (E.analytic j k _ hx.1).differentiableAt
    have hg (k) : DifferentiableAt ℂ (g k) x := (h.1 k _ hx).differentiableAt
    have he (k) : DifferentiableAt ℂ (fun t => f k t * g k t) x := (hf k).mul (hg k)
    change fderiv ℂ (fun t => ∑ k, f k t * g k t) x (A.tangent i x) = _
    rw [fderiv_fun_sum (fun k _ => he k),_root_.sum_apply]
    change _ = (∑ k, partialAt A (f k) i x * g k x) + ∑ k, f k x * (Y i x *ᵥ X x) k
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_fun_mul (hf k) (hg k),_root_.add_apply,_root_.smul_apply,_root_.smul_apply,smul_eq_mul,smul_eq_mul,
      ← h.2 _ hx i k,add_comm,mul_comm (g k x)]
    rfl
  change _ = (lifted A B i x *ᵥ (E.rows x *ᵥ X x)) j
  rw [h',mulVec_mulVec,mulVec_mulVec,← E.rule x hx.1 i,add_mulVec,Pi.add_apply]

theorem germs {α : Type*} [TopologicalSpace α] {p : α → Space (n+a)} {w : α → Horizontal.Vector r}
    (h : Germs A Y p w) : Germs A (lifted A B) p (fun t => E.apply (p t) (w t)) := by
  intro t
  obtain ⟨U,ho,hu,X,hX,hv⟩ := h t
  exact ⟨U,ho,hu,_,E.solves hX,hv.mono fun _ he => congrArg _ he⟩

end Embedding

end Embedding

/-!
## Analytic definability of pairings on a finite projection
-/

section Path

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential Matrix Continuation Volumes MvPolynomial
open Converse (Def Scalar)
open Stokes.Description
open SharpPeriods.Bundle (Semi)

variable {n a r l k v : ℕ}

abbrev size (k n a : ℕ) := k+((n+a)+(n+a))

variable (A : Affine n a) (Y : LocalCoeffs n a r) (W : Set (RealSpace (size k n a)))
  (T : Set (RealSpace ((size k n a+v)+(r+r)))) (V : RealSpace k → RealSpace v → Prop)

/-- Only the evaluation of the transported vector must be
independent of the choice of path. -/
def Continued := ∀ x ∈ W, ∃ c : Horizontal.Vector r, ∀ y (γ : Path x y), (∀ t, γ t ∈ W) →
  ∃ w : unitInterval → Horizontal.Vector r, Germs A Y (fun t => Grid.join (γ t)) w ∧ w 0 = c ∧
    Value T (fun x => V (initial x)) y (w 1)

namespace Embedding

variable {A Y} {B : Ordinary n l} (H : Embedding A Y B)

def change (x : RealSpace ((size k n a+v)+(l+l))) : RealSpace ((size k n a+v)+(r+r)) :=
  let p : RealSpace (size k n a+v) := initial x
  Fin.append p (Grid.split (values H.recover (Grid.join (initial p : RealSpace (size k n a))) *ᵥ Grid.join x))

theorem change_scalar (i : Fin ((size k n a+v)+(r+r))) : Scalar (fun z => H.change (k := k) (v := v) z i) := by
  have ht := Copy.left (size k n a+v) (l+l)
  have hx := (Copy.left (size k n a) v).comp ht
  have hc := Bundle.join_poly (Tuple.copy (Copy.refl ((size k n a+v)+(l+l))))
  unfold change
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact Scalar.poly (Tuple.copy ht i)
  | right i =>
    simp only [Fin.append_right]
    exact Semi.split (Semi.action (Bundle.join_poly (Tuple.copy hx)) (fun z => Semi.of_poly (hc z)) H.recover) i

variable {W T V}

theorem continued (hm : MapsTo Grid.join W A.part) (hb : MapsTo (A.u ∘ Grid.join) W B.base)
    (hc : Continued A Y W T V) :
    Transported B W (A.u ∘ Grid.join) (Value (H.change ⁻¹' T) (fun x => V (initial x))) := by
  intro x hx
  obtain ⟨c,he⟩ := hc x hx
  refine ⟨H.apply (Grid.join x) c,fun y γ hγ => ?_⟩
  obtain ⟨w,hw,h₀,h₁⟩ := he y γ hγ
  have hp := Grid.join_continuous.comp γ.continuous
  have h := (H.germs hw).push hp (fun t => hm (hγ t)) (fun t => hb (hγ t))
  refine ⟨_,h,by simp [h₀],fun z => ?_⟩
  have hy : Grid.join y ∈ A.part := γ.target ▸ hm (hγ 1)
  simpa only [Bundle.read,mem_preimage,change,initial_append,Grid.join_split,Path.target,H.recover_apply hy] using h₁ z

include H in
theorem definable {P : CPoly n} {C : Ordinary.Numerators n l} (hp : P ≠ 0) (h : B.OnPrincipal P C)
    (N : Principal.NilModel P C) (hW : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part)
    (hb : ∀ x ∈ W, eval (A.u (Grid.join x)) P ≠ 0) (ht : Def Leaves T) (hc : Continued A Y W T V) :
    Def Leaves (outputs (initial '' W) V) :=
  cart_outputs hp h N hW (fun i => A.eqs (i.castAdd a)) hb (Bundle.pull_def H.change_scalar ht)
    (H.continued hm (fun _ hx => h.into (hb _ hx)) hc)

end Embedding

end Path

/-!
## Single-valued period branches and algebraic pairings
-/

section Single

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential Matrix Continuation Volumes MvPolynomial
open Converse (Def Scalar)
open Stokes.Description
open SharpPeriods.Bundle (Semi)

variable {n a r l k v : ℕ} (A : Affine n a) (Y : LocalCoeffs n a r)
  (W : Set (RealSpace (size k n a))) (Q : Fin v → Fin r → Fraction (n+a)) (f : RealSpace k → Space v)

def Single := ∀ x ∈ W, ∃ c : Horizontal.Vector r, ∀ y (γ : Path x y), (∀ t, γ t ∈ W) →
  ∃ w : unitInterval → Horizontal.Vector r, Germs A Y (fun t => Grid.join (γ t)) w ∧ w 0 = c ∧
    values Q (Grid.join y) *ᵥ w 1 = f (initial y)

def graph := Cycles.mapGraph (initial '' W) (Grid.split ∘ f)

def pairing := {z : RealSpace ((size k n a+(v+v))+(r+r)) |
  suffix (initial z) = Grid.split (values Q (Grid.join (initial (initial z) : RealSpace (size k n a))) *ᵥ Grid.join z)}

theorem pairing_test : Described (· ∈ pairing (k := k) Q) := by
  have ht := Copy.left (size k n a+(v+v)) (r+r)
  have hx := (Copy.left (size k n a) (v+v)).comp ht
  have hy := (Copy.right (size k n a) (v+v)).comp ht
  have hc := Bundle.join_poly (Tuple.copy (Copy.refl ((size k n a+(v+v))+(r+r))))
  have hr := Semi.action (Bundle.join_poly (Tuple.copy hx)) (fun z => Semi.of_poly (hc z)) Q
  exact Scalar.described (Semi.split hr) (P := fun z w => suffix (initial z) = w)
    (fun hu hv => ((Tuple.copy hy).pre hu).eqv hv)

variable {A Y W Q f}

theorem Single.continued (h : Single A Y W Q f) : Continued A Y W (pairing Q) (fun x z => z = Grid.split (f x)) := by
  intro x hx
  obtain ⟨c,hc⟩ := h x hx
  refine ⟨c,fun y γ hg => ?_⟩
  obtain ⟨w,hw,h₀,h₁⟩ := hc y γ hg
  exact ⟨w,hw,h₀,fun _ => by simp only [Bundle.read,pairing,mem_ofPred_eq,initial_append,suffix_append,Grid.join_split,h₁]⟩

theorem Embedding.graph {B : Ordinary n l} (H : Embedding A Y B)
    {P : CPoly n} {C : Ordinary.Numerators n l} (hp : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)
    (hW : Described (· ∈ W)) (hm : MapsTo Grid.join W A.part)
    (hb : ∀ x ∈ W, eval (A.u (Grid.join x)) P ≠ 0) (hc : Single A Y W Q f) :
    Def Leaves (graph W f) :=
  H.definable hp h N hW hm hb (Def.signs Leaves (pairing_test Q).choose_spec) hc.continued

end Single

end
end SharpPeriods.Descent
