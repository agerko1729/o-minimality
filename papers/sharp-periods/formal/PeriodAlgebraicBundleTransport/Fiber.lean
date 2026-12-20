module

public import PeriodAlgebraicBundleTransport.Carrier

@[expose] public section

/-! # Restriction of a weighted cochain to an ordinary fiber -/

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

open Weighted
namespace Special
variable {x : Pt K} {T : Rings ℂ G} (Y : T.Presentation) (g : Morphism x S T.abs)
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem point (i z) : S.projection i (g.point i z) = x := (g.place.map i z).prop
variable (hx : x ∈ O)
omit [∀i,Algebra.Smooth K (S.R i)] in
include hx in
theorem lies (i z) : g.point i z ∈ Inside.locus S O i := by
  change S.projection i _ ∈ O;rw [point];exact hx
abbrev ord := (Evaluation.map T.square (S.fiber_cancel x) g.place).total
abbrev left := (ord g).comp (Inside.view x hx)
abbrev right := ((T.tame Y).pull (Inside.tame S E O) g.points T.square S.square
  (fun i _ _ h => ⟨fun _ => lies g hx i _,SmoothDescent.tame_forward (E i) (Y i) (g.map i) h.2⟩)).total
omit [∀i,Algebra.Smooth K (S.R i)] in
theorem square : Map.Commutes (left g hx) (right (E := E) Y g hx)
    (Inside.comparison S E O).total (T.restrict Y).total := fun _ => rfl

theorem project (v : S.absolute.E) : g.rel.f ((P A).π.f v) = g.abs.total.f v := by
  funext i n
  change g.pull i n (forget K (S.R i) n (v i n)) = DeRham.pull (g.map i) n (v i n)
  rw [← g.project]
  obtain ⟨z,e⟩ := DeRham.symbol_surj ℂ (DeRham.pull (g.map i) n (v i n))
  rw [← e,forget_sum]
variable (C : Carrier S E O w)
theorem slot (j v) : (right (E := E) Y g hx).f (C.slot j v) = w x j • (T.integrate Y).total.f (g.rel.f ((P A).π.f v)) := by
  rw [project]
  funext i n σ
  let a := C.a i j
  let f := g.map i
  let b := algebraMap ℂ (T.R i) (w x j)
  let τ : AlgebraicBundleCompare.simplex (E i) (Inside.locus S O i) n :=
    ⟨(g.point i).comp σ.val,fun _ => lies g hx i _,SmoothDescent.tame_forward (E i) (Y i) f σ.prop.2⟩
  have he (z) : (C.M i).eval (τ.val z) a = (Extension.pure (Y i) univ).eval (σ.val z) b := by
    rw [C.same i _ (τ.prop.1 z)]
    change w (S.projection i (g.point i _)) j = (Y i).value b ((Y i).store _)
    rw [point,(Y i).value_store,(σ.val z).commutes];rfl
  have hh := Extension.natural (C.M i) (Extension.pure (Y i) univ) f (v i) τ σ (fun _ => rfl) a b he
  rw [Extension.single] at hh
  exact hh.symm
end Special

end SharpPeriods.AlgebraicBundleTransport


end

/-! ## Ordinary integration agrees with the rows of the algebraic module on every fiber -/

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
variable (C : Carrier S E O w) (V : Forms A) (h : C.Along A)
    (v : (Inside.ordinary S O).H)
    (hv : (Inside.comparison S E O).total.h v = (Inside.active S E O).cls (C.cocycle A V h))
    {x : Pt K} (hx : x∈O)
include hv in
theorem restrict {T : Rings ℂ G} (Y : T.Presentation) (g : Morphism x S T.abs) :
    (Special.left g hx).h v = ∑ j,w x j • T.comparison Y (g.rel.h (A.v j).val) := by
  let p := Special.right (E := E) Y g hx
  let q := (T.integrate Y).total
  have ee : p.z (C.cocycle A V h) = ∑ j,w x j • q.z (g.rel.z (V.z j)) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change p.f (C.mix V.v) = _
    unfold mix;rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Special.slot A Y g hx C,V.proj];rfl
  apply (T.captures Y).1
  rw [(Special.square (E := E) Y g hx).classes,hv,p.cls,ee]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [T.determines,← V.repr,g.rel.cls,q.cls]
variable [Algebra.Smooth ℂ K]
include hv in
theorem evaluates (b : Cycle S k x) :
    Inside.pair k x hx v b = ∑ j,w x j * A.row x b j := by
  let X := A.atPoint x
  let g := X.map
  let c := X.order.symm b
  let Y := X.presentation
  have hc : g.place.betti k c = b := X.order.apply_symm_apply b
  have he := Evaluation.natural X.T.square (S.fiber_cancel x) g.place k ((Inside.view x hx).h v) c
  refine ((congrArg (Inside.pair k x hx v) hc.symm).trans he.symm).trans ?_
  rw [← Map.trans]
  change Evaluation.pairing _ k ((Special.left g hx).h v) c = _
  rw [C.restrict A V h v hv hx Y g]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl
include h in
theorem travels (e : Inside.Captures S E O)
    {y : Pt K} (γ : Path x y) (hp : ∀i,γ i ∈ O)
    (a : Cycle S k x) (b : Cycle S k y) (hab : Related S γ k a b) :
    (∑ j,w x j * A.row x a j) = ∑ j,w y j * A.row y b j := by
  obtain ⟨V⟩ := forms A
  obtain ⟨s,hs⟩ := (Inside.captures S E O e).2 ((Inside.active S E O).cls (C.cocycle A V h))
  have h₀ : x∈O := γ.source ▸ hp 0
  have h₁ : y∈O := γ.target ▸ hp 1
  rw [← C.evaluates A V h s hs h₀,← C.evaluates A V h s hs h₁]
  exact Inside.travels γ hp h₀ h₁ k s a b hab
end Carrier

end SharpPeriods.AlgebraicBundleTransport
