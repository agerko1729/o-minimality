module

public import PeriodBundle.Continuation
public import PeriodDescent.Nilpotence

@[expose] public section

/-!
# Polynomial projection of Cartesian parameters
-/

namespace SharpPeriods.Descent

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Definable readouts of arithmetic horizontal sections
-/

section Read

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential Matrix Continuation Volumes
open Converse (Def Scalar)
open Stokes.Description
open SharpPeriods.Bundle (Semi)

variable {v k n r l b d : ℕ} {B : Ordinary n r} {U : Set (RealSpace k)} {p : RealSpace k → Space n}
  {V : RealSpace k → RealSpace v → Prop} {T : Set (RealSpace ((k+v)+(r+r)))}

def recover (K : Rect r l) (x : RealSpace ((k+v)+(l+l))) : RealSpace ((k+v)+(r+r)) :=
  Fin.append (initial x) (Grid.split (K *ᵥ Grid.join x))

theorem recover_scalar (K : Rect r l) (i : Fin ((k+v)+(r+r))) : Scalar (fun z => recover (k := k) (v := v) K z i) := by
  have h := Bundle.join_poly (Tuple.copy (Copy.refl ((k+v)+(l+l))))
  unfold recover
  induction i using Fin.addCases with
  | left i => simp only [Fin.append_left]; exact Scalar.poly (Tuple.copy (Copy.left _ _) i)
  | right i =>
    simp only [Fin.append_right]
    refine Semi.split (fun b => Semi.sum fun a => ?_) i
    exact Semi.of_poly ((Cyclic.CP.const (K b a)).mul (h a))

def Value (T : Set (RealSpace ((k+v)+(r+r)))) (V : RealSpace k → RealSpace v → Prop) (x : RealSpace k)
    (u : Horizontal.Vector r) := ∀ y, Bundle.read T x u y ↔ V x y

theorem local_outputs (P : Horizontal.Patch B U p) (ht : Def Leaves T) (h : Transported B U p (Value T V)) :
    Def Leaves (outputs P.source V) := by
  have hv := Transported.chart h P.chart P.continuous_parameter
    (show ∀ y ∈ locus P.s P.relation, P.parameter y ∈ U ∧ p (P.parameter y) = P.chart.map (Grid.join y) from
      fun y hy => P.maps_parameter y hy.1 hy.2)
  have hm : Continues P.chart.system (locus P.s P.relation) Grid.join (agrees P.rows (recover P.recover ⁻¹' T) V) := by
    intro x hx
    obtain ⟨c,hc⟩ := hv x hx
    refine ⟨c,fun y γ hγ => ?_⟩
    obtain ⟨w,hw,h₀,h₁⟩ := hc y γ hγ
    have hy : y ∈ locus P.s P.relation := γ.target ▸ hγ 1
    refine ⟨w,hw,h₀,fun z => ?_⟩
    rw [mem_preimage,recover,initial_append,Grid.join_split,mulVec_mulVec,P.identity _ hy.2,one_mulVec]
    exact h₁ z
  exact readout P.rows P.coefficients P.left P.circle P.signs (Bundle.pull_def (recover_scalar P.recover) ht) hm

theorem principal_outputs {P : CPoly n} {C : Ordinary.Numerators n r} (hp : P ≠ 0)
    (h : B.OnPrincipal P C) (N : Principal.NilModel P C) (I : Input k n d b)
    (hI : MapsTo (baseMap I.map) I.source {x | MvPolynomial.eval x P ≠ 0}) (ht : Def Leaves T)
    (hv : Transported B I.source (baseMap I.map) (Value T V)) : Def Leaves (outputs I.source V) := by
  obtain ⟨b₀,hb⟩ := Principal.cover_of_nil hp h N
  let c := max b₀ b
  obtain ⟨S⟩ := hb c (le_max_left ..)
  let I' : Input k n d c := ⟨I.source,I.map,I.regular,
    fun i => ⟨(I.degrees i).1.trans (le_max_right ..),(I.degrees i).2.trans (le_max_right ..)⟩,I.signs⟩
  let Y := S.family I' hI
  obtain ⟨J,_,hJ⟩ := Y.scale_exists 0
  obtain ⟨A,_⟩ := Y.select_bound hJ
  have hy : Complete Y := fun _ hx => mem_iUnion.mpr (S.cover _ (hI hx))
  have he : I.source = ⋃ i, id '' (A.atlas.patch i).source := by
    simp only [image_id]
    exact subset_antisymm (Complete.covers Y A hy) (iUnion_subset fun i => (A.atlas.patch i).source_sub)
  exact Continuation.cover _ (fun _ => id) (fun _ => Copy.refl _) he (fun i => local_outputs (A.atlas.patch i) ht hv)

end Read

/-!
## Polynomial projection of Cartesian parameters
-/

section Inputs

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal Exponential Matrix Continuation Volumes MvPolynomial
open Converse (Def)
open Stokes.Description

variable {k n m r v : ℕ}

def cart (k : ℕ) (i : Fin m) : CPoly (k+(m+m)) := X (Grid.first k i) + X (Grid.second k i) * C Complex.I

theorem eval_cart (w : RealSpace (k+(m+m))) (i : Fin m) : eval (liftReal w) (cart k i) = Grid.join w i := by
  rw [cart,map_add,map_mul,eval_X,eval_X,eval_C]
  exact Complex.re_add_im (Grid.join w i)

def cartMap (k : ℕ) (Q : Fin n → CPoly m) (i : Fin n) : Fraction (k+(m+m)) := ⟨bind₁ (cart k) (Q i),1⟩

theorem eval_cartMap (Q : Fin n → CPoly m) : baseMap (cartMap k Q) = evaluate Q ∘ Grid.join := by
  funext w i
  simp only [baseMap,point,cartMap,Fraction.value,map_one,div_one]
  change eval₂Hom (RingHom.id ℂ) (liftReal w) (bind₁ (cart k) (Q i)) = _
  rw [eval₂Hom_bind₁,show (fun t => eval₂Hom (RingHom.id ℂ) (liftReal w) (cart k t)) = Grid.join w
    from funext (eval_cart w)]
  rfl

theorem input_cart {W : Set (RealSpace (k+(m+m)))} (hW : Described (· ∈ W)) (Q : Fin n → CPoly m) :
    ∃ c d, ∃ I : Input (k+(m+m)) n c d, I.source = W ∧ baseMap I.map = evaluate Q ∘ Grid.join := by
  obtain ⟨c,hc⟩ := hW
  let f := cartMap k Q
  let d := Finset.univ.sup (fun i => (f i).num.totalDegree)
  have hu : regularBase f W := fun _ _ _ => by simp [f,cartMap,Fraction.regular]
  have hd : degreeBound f d := fun i => ⟨Finset.le_sup (f := fun t => (f t).num.totalDegree) (Finset.mem_univ i),
    by simp [f,cartMap]⟩
  exact ⟨_,d,⟨W,f,hu,hd,Cycles.Tests.budget hc⟩,rfl,eval_cartMap Q⟩

theorem cart_outputs {B : Ordinary n r} {P : CPoly n} {C : Ordinary.Numerators n r}
    (hp : P ≠ 0) (h : B.OnPrincipal P C) (N : Principal.NilModel P C)
    {W : Set (RealSpace (k+(m+m)))} (hW : Described (· ∈ W)) (Q : Fin n → CPoly m)
    (hm : MapsTo (evaluate Q ∘ Grid.join) W {x | eval x P ≠ 0})
    {T : Set (RealSpace (((k+(m+m))+v)+(r+r)))} (ht : Def Leaves T)
    {V : RealSpace k → RealSpace v → Prop}
    (hv : Transported B W (evaluate Q ∘ Grid.join) (Value T (fun x => V (initial x)))) :
    Def Leaves (outputs (initial '' W) V) := by
  obtain ⟨_,_,I,he,he'⟩ := input_cart hW Q
  have hg := principal_outputs hp h N I (by rwa [he,he']) ht (V := fun x => V (initial x)) (by rwa [he,he'])
  rw [he] at hg
  exact outputs_image initial W (Copy.left ..) hg

end Inputs

end
end SharpPeriods.Descent
