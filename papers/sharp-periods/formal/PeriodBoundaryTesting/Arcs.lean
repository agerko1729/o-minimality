module

public import PeriodBoundaryInvariance.Theorem

@[expose] public section

/-!
# Deforming a meromorphic disc to an algebraic disc in one chart
-/

namespace SharpPeriods.BoundaryTesting

open Set Filter Function Topology AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Ramification of algebraic arcs
-/

section d11arc

open scoped Classical CurveTest CurveTest.DiscGerm
open RelativeBetti.DiscMonodromy (Germ)
open CurveTest (Arc)
variable {R : Type} [CommRing R] [Algebra ℂ R] {c:ℝ} (γ:Arc R c) {n:ℕ} (hn:0<n)
def germ : Germ R := ⟨γ.point,γ.meromorphic⟩
theorem same : (germ γ).germ=γ.germ :=
  AlgHom.ext fun _=>((germ γ).germ_rep _).unique (γ.germ_rep _)

open Polynomial in
theorem expansion (z : ℂ) (n:ℕ) :
    (evalRingHom z).comp (expand ℂ n).toRingHom=evalRingHom (z^n) := by
  ext <;> simp

def ramify : Arc R (c/n) where
  point z := γ.point (z^n)
  analytic a z hz hb := by
    have hk := BoundaryDisc.down hn (show z∈BoundaryDisc.puncture (c/n) from ⟨hz,hb⟩)
    exact (γ.analytic a (z^n) hk.1 hk.2).comp (f:=fun w:ℂ=>w^n) (x:=z) (analyticAt_id.fun_pow n)
  meromorphic a := ((BoundaryPull.power n hn).rep (γ.germ_rep a)).meromorphic
  algebraic a := by
    obtain ⟨p,hp,he⟩ := γ.algebraic a
    let f := (Polynomial.expand ℂ n).toRingHom
    have hf := Polynomial.map_injective f (Polynomial.expand_injective hn)
    refine ⟨p.map f,fun h=>hp (hf (h.trans (Polynomial.map_zero _).symm)),?_⟩
    filter_upwards [((BoundaryPull.power n hn).tendsto.eventually he)] with z hz
    rw [Polynomial.eval₂_map,expansion]
    exact hz

theorem ramify_germ : (ramify γ hn).germ=(BoundaryPull.power n hn).field.comp γ.germ :=
  AlgHom.ext fun x=>((ramify γ hn).germ_rep x).unique ((BoundaryPull.power n hn).rep (γ.germ_rep x))

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy AlgebraicBundle
open scoped Schemes
variable {X:Schemes.Space} (U:Op X) (G:CurveTest.Arc (Op.ring U) c)
theorem near : Near (algebraic U G) U (germ G) := .of_forall fun _ _=>rfl
theorem meromorphic : Meromorphic (algebraic U G) := ⟨_,_,near U G⟩
theorem power : algebraic U (ramify G hn)=(algebraic U G).comp (AdmissibleBetti.power c hn) :=
  ContinuousMap.ext fun _=>rfl

end d11arc

/-!
## Relative monodromy along a freely homotopic punctured disc
-/

section d11hom

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c:ℝ}
variable {W : AdmissibleBetti.Filtration P l} {b:Fin l→ℤ} (H : AdmissibleBetti.Weights W b)
    {f g : C(punctured c,Schemes.Point X)}
include H
theorem homotopy (hf : Meromorphic f) (hg : Meromorphic g) (w : C(unitInterval × punctured c,Schemes.Point X))
    (h₀ : ∀z,w (0,z)=f z) (h₁ : ∀z,w (1,z)=g z) :
    AdmissibleBetti.All f W b ↔ AdmissibleBetti.All g W b := by
  let _ : ContractibleSpace unitInterval := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  let q : C(unitInterval × left c,Schemes.Point X) :=
    w.comp ⟨fun x => (x.1,parameter c x.2), continuous_fst.prodMk ((parameter c).continuous.comp continuous_snd)⟩
  let d : C(unitInterval × left c,unitInterval × left c) :=
    ⟨fun x => (x.1,RelativeBetti.Monodromy.translate c x.2),
      continuous_fst.prodMk ((RelativeBetti.Monodromy.translate c).continuous.comp continuous_snd)⟩
  have hd (x) : q (d x) = q x := congrArg (fun a => w (x.1,a)) (periodic c x.2)
  let u : left c := ⟨↑(c-1),show c-1<c by linarith⟩
  let a := AdmissibleBetti.turn u
  have hA := AdmissibleBetti.turns f u
  have hB := AdmissibleBetti.turns g u
  have hf' : Lifted q (0,u) (d (0,u)) (a.map f.continuous) := by
    obtain ⟨v,hv⟩ := hA
    exact ⟨v.map (continuous_const.prodMk continuous_id),fun t => (hv t).trans (h₀ _).symm⟩
  have hg' : Lifted q (1,u) (d (1,u)) (a.map g.continuous) := by
    obtain ⟨v,hv⟩ := hB
    exact ⟨v.map (continuous_const.prodMk continuous_id),fun t => (hv t).trans (h₁ _).symm⟩
  obtain ⟨p,hp⟩ := RelativeBetti.Monodromy.square q d hd (n:=1) hf' hg'
  rw [AdmissibleBetti.nonzero f H hf hA (one_ne_zero : (1:ℕ)≠0) (.inl rfl),
    AdmissibleBetti.nonzero g H hg hB (one_ne_zero : (1:ℕ)≠0) (.inl rfl)]
  exact (AdmissibleBetti.across H (RelativeBetti.DiscMonodromy.puncture f P hf a).homology p hp).1

end d11hom

/-!
## Deforming a meromorphic disc to an algebraic disc in one chart
-/

section d11detect

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {d : ℤ} {l:ℕ} {k:ℕ→ℤ} {c:ℝ}
open AlgebraicBundle
open scoped AffineRings
variable (D : Image P) {W : AdmissibleBetti.Filtration P l} {b:Fin l→ℤ} (H : AdmissibleBetti.Weights W b)
  (f : C(punctured c,Schemes.Point X)) (C : Chart D.M) (G : Germ C.ring)

include H
theorem deform (h : Near f C.U G) :
    ∀ᶠ a in atBot,∃γ:CurveTest.Arc C.ring a,
      AdmissibleBetti.All f W b ↔ AdmissibleBetti.All (algebraic C.U γ) W b := by
  have hf : Meromorphic f := ⟨_,_,h⟩
  have hs := RelativeBetti.DiscMonodromy.deform G (Variation.SmoothBase.smooth_equations C.coordinates).some C.coordinates
  filter_upwards [eventually_le_atBot c,CurveTest.small h,hs] with a ha he hg
  let y : C(C.ring →ₐ[ℂ] ℂ,Schemes.Point X) := ⟨Op.point C.U,(Op.embedding C.U).continuous⟩
  obtain ⟨γ,w,hw⟩ := hg
  have hq : Near (f.comp (widen ha)) C.U G := .of_forall fun z hz=>he _ hz.1 hz.2 (widen ha ⟨z,hz⟩).property
  refine ⟨γ,(AdmissibleBetti.shrink f H hf ha).symm.trans (homotopy H ⟨_,_,hq⟩ (meromorphic C.U γ) (y.comp w) ?_ ?_)⟩
  · intro z
    exact (congrArg y (hw z).1).trans (he z.val z.property.1 z.property.2 (widen ha z).property).symm
  exact fun z=>congrArg y (hw z).2

theorem monodromy : (∀ (J : Chart D.M) (a : ℝ) (γ:CurveTest.Arc J.ring a),AdmissibleBetti.All (algebraic J.U γ) W b) ↔
    ∀a (f:C(punctured a,Schemes.Point X)), Meromorphic f → AdmissibleBetti.All f W b := by
  constructor
  · intro h c f hf
    obtain ⟨C,G,hG⟩ := BoundaryMixed.chart D hf
    obtain ⟨_,γ,he⟩ := (deform D H f C G hG).exists
    exact he.mpr (h C _ γ)
  exact fun h C c γ=>h c _ (meromorphic C.U γ)

end d11detect

end
end SharpPeriods.BoundaryTesting
