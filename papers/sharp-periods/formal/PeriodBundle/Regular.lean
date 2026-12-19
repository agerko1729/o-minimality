module

public import PeriodBundle.Atlas
public import PeriodBundle.Forms

@[expose] public section

/-!
# Period graphs on logarithmic compactifications
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Algebraic input for smooth charts and connections
-/

section Local

open Matrix Exponential SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial

variable {j r m n a : ℕ}

/-- The nonsingular locus of a principal affine patch. The
Jacobian is for the local parameters together with the equations. -/
def implicit (E : Fin (n+a) → CPoly (n+a)) (u : CPoly (n+a)) : Affine n a where
  eqs := E
  domain := {z | eval z u ≠ 0 ∧ (matrix E z).det ≠ 0}
  isOpen := by
    have h : Continuous (fun z => (matrix E z).det) :=
      continuous_iff_continuousAt.mpr fun z => (analytic_det (fun _ _ => eval_analytic _ z)).continuousAt
    exact (isOpen_ne_fun (continuous_eval u) continuous_const).inter (isOpen_ne_fun h continuous_const)
  nonsingular _ h := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.2)

def formValue (H : Fin j → Fin r → Fin r → Fraction j) : OneForm j r := fun i => values (H i)

def Flat.algebraic (U : Set (Space j)) (H : Fin j → Fin r → Fin r → Fraction j)
    (hH : ∀ x ∈ U, ∀ i p q, (H i p q).regular x)
    (hF : ∀ x ∈ U, ∀ v w, Tangent U x v → Tangent U x w →
      pullTerm (formValue H) x v w + contract (formValue H) x w * contract (formValue H) x v =
        pullTerm (formValue H) x w v + contract (formValue H) x v * contract (formValue H) x w) : Flat j r where
  base := U
  form := formValue H
  analytic i p q x hx := (H i p q).analytic (hH x hx i p q)
  curvature := hF

variable {B : Flat j r} (P : Projection B) {U : Set (Space j)} (ι : U → Cyclic.Ambient m) (x : Cyclic.Ambient m)

/-- Local algebraic coordinates on a principal open of a
projective chart, independent of any period pairing. -/
def Projection.Local := ∃ (i : Fin (m+2)) (c : Fin (P.n+P.a) → Fraction (m+2)) (w : CPoly (m+2)),
  Cyclic.col i x i ≠ 0 ∧ (∀ t, (c t).regular (Cyclic.normal i x)) ∧ eval (Cyclic.normal i x) w ≠ 0 ∧
  point c (Cyclic.normal i x) ∈ P.chart.part ∧
  ∀ y : U, Cyclic.col i (ι y) i ≠ 0 → eval (Cyclic.normal i (ι y)) w ≠ 0 →
    point c (Cyclic.normal i (ι y)) ∈ P.chart.domain →
    point c (Cyclic.normal i (ι y)) ∈ P.chart.good ∧ P.base (point c (Cyclic.normal i (ι y))) = y.val

variable {ι x P}

theorem Projection.Local.etale {v : ℕ} (L : Logarithmic B) (h : L.proj.Local ι x)
    {Q : Space j → Rect v r} (hQ : RegularMatrix B.base Q) : Nonempty (EtaleAt ι (L.sheet hQ) x) := by
  obtain ⟨i,c,w,hi,hc,hw,hp,hy⟩ := h
  exact ⟨⟨i,hi,c,w,hc,hw,hp,hy⟩⟩

theorem LogForm.RationalExponents.real {A : Affine n a} {F : LogForm A r} (h : F.RationalExponents) : F.Real := by
  intro x hx i hi b hb
  obtain ⟨q,rfl⟩ := h x hx i hi b hb
  simp

end Local

/-!
## Period graphs on logarithmic compactifications
-/

section Regular

open SharpLN SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Volumes
open Stokes.Description
open Converse (Def)

variable {j v k d : ℕ}

namespace Atlas

variable (A : Atlas j v)

/-- Local algebraic data for a flat bundle with a logarithmic
extension of real exponents on an SNC compactification. In
particular all rational exponents are allowed. -/
def Regular := ∃ (m : ℕ) (Y : Projective m) (ι : A.base → Cyclic.Ambient m),
  (∀ y, ι y ∈ Y.space) ∧ ∀ x ∈ Y.space, ∃ (i : A.Label) (P : Projection (A.frame i)),
    P.Local ι x ∧ ∃ G : LogGauge P, G.form.Real

theorem Regular.projective {A : Atlas j v} (h : A.Regular) : A.ProjectiveFrames := by
  obtain ⟨m,Y,ι,hi,hx⟩ := h
  refine ⟨m,Y,ι,hi,fun x h => ?_⟩
  obtain ⟨i,P,hp,G,hG⟩ := hx x h
  exact ⟨i,G.ofReal hG,Projection.Local.etale (G.ofReal hG) hp (A.regular i)⟩

theorem Regular.covered {A : Atlas j v} (h : A.Regular) : Covered A.base A.stratum.HasCoordinates :=
  h.projective.covered

theorem Regular.definable {A : Atlas j v} (h : A.Regular)
    {U : Set (RealSpace (k+(j+j)))} {E : Set (RealSpace ((k+d)+(v+v)))} {V : RealSpace k → RealSpace d → Prop}
    (hU : Described (· ∈ U)) (hB : ∀ x p, related U x p → p ∈ A.base) (hE : Def Leaves E)
    (hs : A.stratum.Period U E V) : Def Leaves (Continuation.outputs (domain U) V) :=
  h.projective.definable hU hB hE hs

theorem Regular.graph {A : Atlas j v} (h : A.Regular) {U : Set (RealSpace (k+(j+j)))} {f : RealSpace k → Space v}
    (hU : Described (· ∈ U)) (hB : ∀ x p, related U x p → p ∈ A.base)
    (hf : A.stratum.Single U f) : Def Leaves (Bundle.graph U f) :=
  h.projective.graph hU hB hf

def FlatSection (U : Set (RealSpace (k+(j+j)))) (u : RealSpace k → Space j → A.State) :=
  ∀ x p, related U x p → u x p ∈ A.fiber p ∧ ∃ W, IsOpen W ∧ p ∈ W ∧ ∃ g, A.Section W g ∧
    ∀ᶠ y in 𝓝 (x,p), related U y.1 y.2 → u y.1 y.2 = g y.2

theorem FlatSection.single {A : Atlas j v} {U : Set (RealSpace (k+(j+j)))} {u : RealSpace k → Space j → A.State}
    {f : RealSpace k → Space v} (h : A.FlatSection U u)
    (he : ∀ x p, related U x p → A.value p (u x p) = f x) : A.stratum.Single U f := by
  intro x p hx
  refine ⟨u x p,(h x p hx).1,fun γ δ hγ hδ hg hd hm => ?_⟩
  refine ⟨fun t => u (γ t) (δ t),fun t => (h _ _ (hm t)).1,congrArg₂ u hg hd,?_,he _ _ (hm 1)⟩
  intro t
  obtain ⟨W,hW,ht,g,hg',hh⟩ := (h _ _ (hm t)).2
  exact ⟨W,hW,ht,g,hg',((hγ.prodMk hδ).continuousAt.eventually hh).mono fun i hv => hv (hm i)⟩

theorem Regular.flat_graph {A : Atlas j v} (h : A.Regular) {U : Set (RealSpace (k+(j+j)))}
    {f : RealSpace k → Space v} {u : RealSpace k → Space j → A.State}
    (hU : Described (· ∈ U)) (hB : ∀ x p, related U x p → p ∈ A.base)
    (hs : A.FlatSection U u) (he : ∀ x p, related U x p → A.value p (u x p) = f x) :
    Def Leaves (Bundle.graph U f) := h.graph hU hB (hs.single he)

end Atlas

end Regular

end
end SharpPeriods.Bundle
