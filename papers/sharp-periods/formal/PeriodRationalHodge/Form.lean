module

public import PeriodRationalHodge.Fiber

@[expose] public section

/-!
# Flatness of the graded bilinear polarization on actual relative homology paths
-/

noncomputable section

open Set Filter Function Module
open scoped Classical Topology

namespace SharpPeriods.RationalHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods GeometricComparison HodgeBundles
open Hodge.Decomposition MixedComparison
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {depth : Fin l → ℕ}
  {D : Image P} {B : Bifiltered D.F depth} (z : Data P depth)

open RelativeBetti unitInterval
variable {s t : Schemes.Point S} (γ : Path s t) (u : I) {x : Schemes.Point S} (hx : γ u = x)

variable {z} (w : Weights z) (i : Fin l)

def hermitian (z : Data P depth) (x : Schemes.Point S) (i : Fin l) (a b : MixedComparison.V P x) :=
  (z.2.H x i).B ((z.2.H x i).conjugate (z.1.cls x i a)) (z.1.cls x i b)

include w in
theorem flat (a b : z.1.high s i) :
    hermitian z x i (fiber P γ u hx a.val) (fiber P γ u hx b.val) = hermitian z s i a.val b.val := by
  let g (j : I) := hermitian z (γ j) i (fiber P γ j rfl a.val) (fiber P γ j rfl b.val)
  have eq (j : I) {y : Schemes.Point S} (hy : γ j = y) :
      g j = hermitian z y i (fiber P γ j hy a.val) (fiber P γ j hy b.val) := by subst y; rfl
  have c : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro j
    have cd (d : z.1.high s i) : ∃ e ∈ P.germs (γ j),
        e (γ j) = fiber P γ j rfl d.val ∧ e (γ j) ∈ z.1.high (γ j) i ∧
        ∀ᶠ q in 𝓝 j, e (γ q) = fiber P γ q rfl d.val := by
      obtain ⟨e,he,ht,hl⟩ := nearby P.space P.degree P.stable γ j d.val (contracts_scheme S).joins
      exact ⟨e,he,ht,ht.symm ▸ (moves γ j rfl w i.succ d.val).mpr d.property,hl⟩
    obtain ⟨v,hv,ev,pv,tv⟩ := cd a
    obtain ⟨y,hy,ey,py,ty⟩ := cd b
    have h := z.2.flat i _ v hv y hy pv py
    filter_upwards [tv,ty,γ.continuous.continuousAt.eventually h] with q hq tq h'
    change hermitian z _ i (v (γ q)) (y (γ q)) = hermitian z _ i (v (γ j)) (y (γ j)) at h'
    simpa only [g,hq,tq,ev,ey] using h'
  have h := c.apply_eq_of_preconnectedSpace u 0
  rw [eq u hx,eq 0 γ.source] at h
  simpa only [fiber,original] using h

theorem pairing (r : RationalData z) (a b : z.1.grade s i) :
    (z.2.H x i).B (act γ u hx w i a) (act γ u hx w i b) = (z.2.H s i).B a b := by
  obtain ⟨v,hv⟩ := (z.1.low s i).mkQ_surjective ((z.2.H s i).conjugate a)
  obtain ⟨y,hy⟩ := (z.1.low s i).mkQ_surjective b
  have h := flat γ u hx w i v y
  have e (c : z.1.high s i) : z.1.cls s i c.val = (z.1.low s i).mkQ c := by
    unfold Flags.cls
    rw [dite_eq_left c.property]
  unfold hermitian at h
  rwa [class_eq γ u hx w i,class_eq γ u hx w i,e,e,hv,hy,intertwines γ u hx w i r,
    (z.2.H s i).invol] at h

end SharpPeriods.RationalHodge
