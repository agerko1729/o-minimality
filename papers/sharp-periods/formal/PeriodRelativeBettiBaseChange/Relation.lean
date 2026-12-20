module

public import PeriodRelativeBettiBaseChange.Embed
public import PeriodRelativeBettiGeometric.Stratify

@[expose] public section

/-!
# The incidence of two affine charts over a complex scheme is semialgebraic
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open SharpLN.LN Set Topology Stokes.Description Hyperdescent CategoryTheory AlgebraicGeometry
open scoped Classical Schemes Geometric
open Schemes RealCharts

namespace Padding

theorem equal_tuple {n m k} {p : RealSpace n → RealSpace k} {q : RealSpace m → RealSpace n}
    {r : RealSpace m → RealSpace k} (hp : Tuple p) (hq : Tuple q) (hr : Tuple r) :
    Described (fun x => p (q x) = r x) := by
  have h := (hp.pre (Volumes.Copy.left n k)).eqv (Tuple.copy (Volumes.Copy.right n k))
  simpa only [Function.comp_apply,Boxes.initial_append,Boxes.suffix_append] using h.pull (hq.append hr)

variable {X Y S : Space} {m : ℕ} [LocallyOfFiniteType X.hom]

def collection (D : Cover X m) : Collection (Point X) m where
  C i := chart (D.chart i)
  closed i := RealCharts.closed _
  covers x := by
    obtain ⟨i,hi⟩ := D.covers (Schemes.origin x)
    exact ⟨i,by rw [RealCharts.image,Chart.image]; exact hi⟩

variable [LocallyOfFiniteType Y.hom] (C : Chart X) (D : Chart Y) (p : X ⟶ S) (q : Y ⟶ S)

def Rel (v : RealSpace (chart C).dim) (w : RealSpace (chart D).dim) :=
  ∃ (z : (chart C).region) (t : (chart D).region),
    z.val = v ∧ t.val = w ∧ along p ((chart C).f z) = along q ((chart D).f t)

variable {k : ℕ} {u : RealSpace k → RealSpace (chart C).dim} {v : RealSpace k → RealSpace (chart D).dim}

theorem relation (hu : Tuple u) (hv : Tuple v) : Described (fun x => Rel C D p q (u x) (v x)) := by
  let a := C.enter ≫ p
  let b := D.enter ≫ q
  have : LocallyOfFiniteType (affine C.ring).hom := by rw [← C.enter.w]; infer_instance
  have : LocallyOfFiniteType (affine D.ring).hom := by rw [← D.enter.w]; infer_instance
  let Z := Schemes.pull a b
  obtain ⟨n,⟨G⟩⟩ := exists_cover Z
  let W := collection G
  let F (i : Fin n) := (frame C).pre (frame (G.chart i)) (algebraMapOf ((G.chart i).enter ≫ pr₁ a b))
  let H (i : Fin n) := (frame D).pre (frame (G.chart i)) (algebraMapOf ((G.chart i).enter ≫ pr₂ a b))
  have hf (i) : Tuple (F i) := (frame C).pre_poly _ _
  have hh (i) : Tuple (H i) := (frame D).pre_poly _ _
  have eq₁ (i) (z : (W.C i).region) :
      ((RealCharts.points (frame C)).symm (along (pr₁ a b) ((W.C i).f z))).val = F i z.val := by
    change ((RealCharts.points _).symm ((_ ≫ _) ≫ _)).val = _
    rw [Category.assoc]
    exact coordinates _ _ _ _
  have eq₂ (i) (z : (W.C i).region) :
      ((RealCharts.points (frame D)).symm (along (pr₂ a b) ((W.C i).f z))).val = H i z.val := by
    change ((RealCharts.points _).symm ((_ ≫ _) ≫ _)).val = _
    rw [Category.assoc]
    exact coordinates _ _ _ _
  have hd (i : Fin n) : Described (fun x =>
      ∃ y, y ∈ (W.C i).region ∧ F i y = u x ∧ H i y = v x) := by
    apply Described.ex
    intro l g y hg hy
    exact ((W.C i).tame.pull hy).both
      ((equal_tuple (hf i) hy (hu.pre hg)).both (equal_tuple (hh i) hy (hv.pre hg)))
  refine (Described.any hd).of_iff fun x => ?_
  constructor
  · rintro ⟨i,y,hy,he,he'⟩
    let z : (W.C i).region := ⟨y,hy⟩
    refine ⟨_,_,(eq₁ i z).trans he,(eq₂ i z).trans he',?_⟩
    change ((RealCharts.points _ ((RealCharts.points _).symm _) ≫ _) ≫ _) = ((RealCharts.points _ ((RealCharts.points _).symm _) ≫ _) ≫ _)
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply,Category.assoc,Category.assoc]
    exact square_apply a b _
  rintro ⟨z,t,hz,ht,he⟩
  change (RealCharts.points (frame C) z ≫ C.enter) ≫ p = (RealCharts.points (frame D) t ≫ D.enter) ≫ q at he
  rw [Category.assoc,Category.assoc] at he
  obtain ⟨i,y,hy⟩ := W.covers (join a b (RealCharts.points (frame C) z) (RealCharts.points (frame D) t) he)
  refine ⟨i,y.val,y.2,?_,?_⟩
  · rw [← eq₁,hy,along,join_fst,Homeomorph.symm_apply_apply,hz]
  rw [← eq₂,hy,along,join_snd,Homeomorph.symm_apply_apply,ht]

end Padding

end SharpPeriods.RelativeBetti.BaseChange
