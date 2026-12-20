module

public import PeriodAlgebraicBundleCech.Evaluation
public import PeriodAlgebraicBundleCech.Stability

@[expose] public section

/-! # Recovery of the completed period on actual scheme fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ}
    {X Y : Schemes.Space} {C : Schemes.Cover X m} {f : Y ⟶ X}
    (B : Schemes.Regions C f) (p : X ⟶ Schemes.affine K)
    (E : AffineRings.Layout (B.covering p).cochains)
variable [Algebra.FiniteType ℂ K] [Nontrivial K] {k : ℕ} (w : B.Cohomology p k)
abbrev underlying := relative (B.covering p) (plain B p) (B.restricted p w)

theorem agree {Z : Type} [TopologicalSpace Z] {l} {u v : Cycles.Pairing l Z} (e : u=v)
    (t : SharpLN.LN.RealSpace l) : HEq (u.value t) (v.value t) := by subst v; rfl

theorem period (s : Pt K) (v : ((diagram B p).bundle.fiber s).Betti k) :
    B.period p E w (Schemes.specMap s) (linear B p E k s v) =
      AlgebraicBundlePeriod.period (diagram B p) (presentation _ E) s k (underlying B p w) v := by
  let A := B.covering p
  let u := B.restricted p w
  let t := Schemes.atSlot (Schemes.specMap s) E.base
  let r := B.realization p E univ
  let e := Schemes.bettiEquiv p (Schemes.specMap s) f E.base k
  let g := Display.linear A (plain B p) E s k
  let h := (E.bundle.fiber t).identify k
  let y := h.symm (g v)
  have hv : e (linear B p E k s v) = r.equiv k (mem_univ t) y := e.apply_symm_apply _
  have hu : (B.pairing p E w).value t=((B.atlas p E univ).pairing u).value t :=
    eq_of_heq (agree (B.agrees p E w) t)
  rw [Schemes.Regions.period_eq,hu]
  change ((B.atlas p E univ).pairing u).value t (e (linear B p E k s v)) = _
  rw [hv]
  have hc := AlgebraicPairs.agrees r (E.geometry A.constant A.cancel k)
    (E.realize A.constant) Subset.rfl (subset_univ _) u (mem_univ t) y
  refine hc.trans ((congrFun (Form.comparison A (plain B p) E s u).symm y).trans ?_)
  change AlgebraicBundlePeriod.period (diagram B p) (presentation _ E) s k _
    (g.symm (h (h.symm (g v)))) = _
  exact congrArg _ ((congrArg g.symm (h.apply_symm_apply (g v))).trans (g.symm_apply_apply v))

end SharpPeriods.AlgebraicBundleCech


end

/-! ## An affine test scheme and its Hartshorne pairing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCech
open AlgebraicBundleDiagram AlgebraicBundleSheet LocalPeriods
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology AffineRings Schemes AlgebraicGeometry
variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
    {U : Patch S} (T : Atlas p f U)
abbrev terms := diagram T.regions (U.projection p)
abbrev layout := presentation _ T.layout
abbrev class_ {k} (v : T.Classes k) := underlying _ _ v

def patch (k : ℕ) : GeometricDiagram.Link (terms T) k p f (GeometricDiagram.points U.enter) univ where
  homology x := (linear T.regions _ T.layout k x).trans (LocalPeriods.compare p f U (Schemes.specMap x) k)
  travels {x y} γ h a b := by
    let L := link T.regions (U.projection p) T.layout k
    exact (L.travels γ h a b).trans (LocalPeriods.travel p f U _ k (γ.map (GeometricDiagram.spec U.ring).continuous)
      (L.homology x a) (L.homology y b))

theorem value {k : ℕ} (v : T.Classes k) (x : Pt U.ring) (b : ((terms T).bundle.fiber x).Betti k) :
    T.value v (Schemes.specMap x) ((patch T k).homology x b) =
      AlgebraicBundlePeriod.period (terms T) (layout T) x k (class_ T v) b :=
  (T.value_eq v (Schemes.specMap x) (linear T.regions _ T.layout k x b)).trans
    (period _ _ T.layout v x b)

omit [LocallyOfFiniteType S.hom] in
theorem paths (h : Along p f) : AlgebraicBundleApproach.Surjects (terms T) :=
  surjects T.regions _ T.layout (h.base U.enter)

structure Claims : Prop where
  intrinsic : ∀ {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
    {U : Patch S} (T : Atlas p f U) {k : ℕ} (v : T.Classes k) (x : Pt U.ring)
    (b : ((terms T).bundle.fiber x).Betti k),
    T.value v (Schemes.specMap x) ((patch T k).homology x b) =
      AlgebraicBundlePeriod.period (terms T) (layout T) x k (class_ T v) b
  paths : ∀ {S : Schemes.Space} [Smooth S.hom] (P : GeometricPeriods.Pair S)
    {U : Patch S} (T : Atlas P.p P.i U),AlgebraicBundleApproach.Surjects (terms T)

theorem verified : Claims := ⟨fun T _ v x b => value T v x b,fun P _ T => paths T (stable P)⟩
end SharpPeriods.AlgebraicBundleCech
