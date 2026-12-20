module

public import PeriodAlgebraicBundleTransport.Locus
public import PeriodAlgebraicBundleTransport.Extension

@[expose] public section

/-! # Integrating a family of absolute forms with variable coefficients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings Topology
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) (O : Set (Pt K))

open AlgebraicBundleRelative Weighted
variable {r : ℕ} (w : Pt K → Fin r → ℂ)
structure Carrier where
  M : ∀ i,Extension (E i) (Inside.locus S O i)
  a : ∀ i,Fin r → (M i).L
  same : ∀ i x,x ∈ Inside.locus S O i → ∀ j,(M i).eval x (a i j)=w (S.projection i x) j

namespace Carrier
variable {S E O w} (C : Carrier S E O w)
abbrev site := Inside.tame S E O
abbrev grid := (Inside.tame S E O).block S.square
def slot (j : Fin r) : S.absolute.E →ₗ[ℂ] (Inside.active S E O).E :=
  LinearMap.pi fun i => ((C.M i).weigh (C.a i j)).comp (LinearMap.proj i)
theorem slot_eq (j v i) : C.slot j v i=(C.M i).weigh (C.a i j) (v i) := rfl
theorem arrow (j x y e v) :
    (C.M y).weigh (C.a y j) ((S.abs.block.map x y e).f v) =
      ((Inside.tame S E O).arrow x y e).f ((C.M x).weigh (C.a x j) v) := by
  funext n σ
  let τ := S.pointMap x y e
  let p := (Inside.tame S E O).closed x y e n σ.val σ.prop
  refine Extension.natural (C.M x) (C.M y) (S.abs.map x y e) v ⟨τ.comp σ.val,p⟩ σ
    (fun _ => rfl) _ _ (fun z => ?_)
  rw [C.same x _ (p.1 z),C.same y _ (σ.prop.1 z)]
  exact congrArg (fun b => w b j) (S.preserves x y e _)
theorem horiz (j v) :
    C.slot j (S.abs.block.h v) = (grid (S := S) (E := E) (O := O)).h (C.slot j v) := by
  funext y
  rw [slot_eq,Block.horiz,Block.horiz]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun e _ =>
    congrArg (G.weight x y e • ·) (C.arrow j x y e _)
def extra (j : Fin r) (v : S.absolute.E) (i : G.Node) :=
  dx (C.a i j) (toForm (C.M i).c (v i))
theorem deriv (j v i) :
    (Inside.active S E O).d (C.slot j v) i =
      C.slot j (S.absolute.d v) i + G.sign i • (C.M i).send.f (C.extra j v i) := by
  let B := grid (S := S) (E := E) (O := O)
  let Z := S.abs.block
  have h : B.d (C.slot j v) i = C.slot j (Z.d v) i + G.sign i • (C.M i).send.f (C.extra j v i) := by
    rw [Block.vert,slot_eq,slot_eq,Block.vert]
    let M := C.M i
    let a := C.a i j
    change G.sign i • (cochains (E i) _).d (M.send.f (lift M.c a (v i))) =
      M.weigh a (G.sign i • differential ℂ (S.R i) (v i)) + _
    rw [M.send.chain]
    change G.sign i • M.send.f (differential ℂ _ (lift M.c a (v i))) = _
    rw [product,map_add,smul_add,map_smul];rfl
  change B.d (C.slot j v) i + B.h (C.slot j v) i = C.slot j (Z.d v + Z.h v) i + _
  rw [map_add,Pi.add_apply,h,C.horiz]
  exact add_right_comm _ _ _
def mix (v : Fin r → S.absolute.E) := ∑ j,C.slot j (v j)
end Carrier

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Stokes gives a total cocycle along a one-dimensional base direction -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleTransport

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
open AlgebraicBundleBase AlgebraicBundleCut AlgebraicBundleRealization AlgebraicBundleSheet
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} {S : Rings K G}
    [∀i,Algebra.Smooth K (S.R i)] {k : ℕ} (A : Ready S k)

open scoped AffineRings Topology
variable {E : S.Presentation} {O : Set (Pt K)} {w : Pt K → Fin A.r → ℂ}

namespace Carrier
open Weighted
variable (C : Carrier S E O w) (V : Forms A)
def Direction (i) {n} (z : Extension.test (E := E i) (U := Inside.locus S O i) n) :=
  let T := (C.M i).take z
  let c := (C.M i).c
  ∃ (τ : (C.M i).L) (u : Fin A.n → ℂ),
    (∀ l,T.tangent (c (t (S.R i) A.D l))=u l • T.tangent τ) ∧
    ∀ j,T.tangent (C.a i j)=Weighted.rate c T (C.a i) u (Forms.entry (A := A) i) j • T.tangent τ
def Along := ∀ i n (z : Extension.test (E := E i) (U := Inside.locus S O i) n),C.Direction A i z
abbrev remainder (i) :=
  residual (C.M i).c (t (S.R i) A.D) (C.a i) (Forms.entry (A := A) i) (V.vector i) (V.rest i)
theorem zero (h : C.Along A) (i) : (C.M i).send.f (C.remainder A V i) = 0 := by
  apply Extension.null
  intro n z
  obtain ⟨τ,u,h₁,h₂⟩ := h i n z
  exact Weighted.cancel _ _ _ _ _ _ _ _ τ h₁ h₂
theorem differential (i) :
    (Inside.active S E O).d (C.mix V.v) i = G.sign i • (C.M i).send.f (C.remainder A V i) := by
  unfold mix remainder Weighted.residual
  rw [map_sum,Finset.sum_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [deriv,slot_eq,V.node,map_smul,map_add,smul_add]
  rfl
theorem closed (h : C.Along A) : (Inside.active S E O).d (C.mix V.v) = 0 := by
  funext i;rw [differential,zero A C V h,smul_zero];rfl
def cocycle (h : C.Along A) : (Inside.active S E O).Z := ⟨C.mix V.v,C.closed A V h⟩
end Carrier

end SharpPeriods.AlgebraicBundleTransport
