module

public import PeriodBundle.Cover
public import PeriodCyclic.Description

@[expose] public section

/-!
# Definable readout after a meromorphic change of frame
-/

namespace SharpPeriods.Bundle

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Real sign descriptions of complex rational functions
-/

section Semi

open SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial Cycles
open Stokes.Description
open Converse (Scalar)
open Cyclic (CP)

variable {m n k a : ℕ} {f g : RealSpace m → ℂ} {I : Type*}

theorem join_poly {x : RealSpace m → RealSpace (a+(n+n))} (hx : Tuple x) (i : Fin n) :
    CP (fun y => Grid.join (x y) i) := ⟨hx _,hx _⟩

theorem complex_poly {x : RealSpace m → Space n} (hx : ∀ i, CP (fun z => x z i)) (p : CPoly n) :
    CP (fun z => eval (x z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact CP.const c
  | add p q hp hq => simp only [eval_add]; exact hp.add hq
  | mul_X p i hp => simp only [eval_mul,eval_X]; exact hp.mul (hx i)

def Semi (f : RealSpace m → ℂ) := Scalar (fun z => (f z).re) ∧ Scalar (fun z => (f z).im)

namespace Semi

theorem of_poly (h : CP f) : Semi f := ⟨Scalar.poly h.1,Scalar.poly h.2⟩

theorem quotient (hf : CP f) (hg : CP g) : Semi (fun z => f z / g z) := ⟨hf.quotient hg 0,hf.quotient hg 1⟩

theorem fraction {x : RealSpace m → Space n} (hx : ∀ i, CP (fun z => x z i)) (p : Fraction n) :
    Semi (fun z => p.value (x z)) := quotient (complex_poly hx p.num) (complex_poly hx p.den)

theorem add (hf : Semi f) (hg : Semi g) : Semi (fun z => f z + g z) := ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem mul (hf : Semi f) (hg : Semi g) : Semi (fun z => f z * g z) := by
  simp only [Semi,Complex.mul_re,Complex.mul_im]
  exact ⟨(hf.1.mul hg.1).binary (hf.2.mul hg.2) (· - ·) Poly.sub,(hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

theorem sum [Fintype I] {f : I → RealSpace m → ℂ} (h : ∀ i, Semi (f i)) : Semi (fun z => ∑ i, f i z) := by
  classical
  suffices ∀ s : Finset I, Semi (fun z => ∑ i ∈ s, f i z) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using of_poly (CP.const (m := m) 0)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem split {x : RealSpace m → Space n} (h : ∀ i, Semi (fun z => x z i)) (i : Fin (n+n)) :
    Scalar (fun z => Grid.split (x z) i) := by
  induction i using Fin.addCases with
  | left i => simp only [Grid.split,Fin.append_left]; exact (h i).1
  | right i => simp only [Grid.split,Fin.append_right]; exact (h i).2

theorem pull {X : Set (RealSpace (k+(n+n)))} (hX : Described (· ∈ X))
    {x : RealSpace m → RealSpace k} {y : RealSpace m → Space n}
    (hx : Tuple x) (hy : ∀ i, Semi (fun z => y z i)) : Described (fun z => Fin.append (x z) (Grid.split (y z)) ∈ X) :=
  Scalar.described (split hy) (P := fun z w => Fin.append (x z) w ∈ X) (fun hu hv => hX.pull ((hx.pre hu).append hv))

end Semi

end Semi

/-!
## Exact polynomial incidence of a selected disc lift
-/

section Inc

open SharpLN SharpLN.LN Boxes AlgebraicChart Horizontal MvPolynomial Cycles
open Stokes.Description Volumes
open Cyclic (CP)

variable {m n k a j v : ℕ}

theorem less_norm {f : RealSpace m → ℂ} (h : CP f) {R : ℝ} (hr : 0 < R) :
    Described (fun z => ‖f z‖ < R) := by
  have hu : Poly (fun z => Complex.normSq (f z)) := (h.1.mul h.1).add (h.2.mul h.2)
  exact ((Poly.const (R^2)).le hu).neg.of_iff fun z => by
    rw [not_le,← Complex.sq_norm,sq_lt_sq₀ (norm_nonneg _) hr.le]

theorem ball {u : RealSpace m → Space n} (h : ∀ i, CP (fun z => u z i)) (x : Space n) {R : ℝ} (hr : 0 < R) :
    Described (fun z => u z ∈ Metric.ball x R) := by
  simp only [Metric.mem_ball,dist_pi_lt_iff hr]
  simp only [dist_eq_norm]
  exact Described.all fun i => less_norm ((h i).sub (CP.const _)) hr

def selected {A : Affine n a} (D : A.Disc) (y : Space (n+a)) (z : Space n) :=
  y ∈ Metric.ball D.center D.R ∧ evaluate A.eqs y = evaluate (A.targets D.center D.ρ D.order) z

theorem selected_iff {A : Affine n a} (D : A.Disc) (y : Space (n+a)) {z : Space n} (hz : z ∈ polydisc n 32) :
    selected D y z ↔ y = D.lift z :=
  ⟨fun h => (D.select _ hz).unique h ⟨D.within hz,D.equation hz⟩,fun h => h.symm ▸ ⟨D.within hz,D.equation hz⟩⟩

theorem selected_test {A : Affine n a} (D : A.Disc) {y : RealSpace m → Space (n+a)} {z : RealSpace m → Space n}
    (hy : ∀ i, CP (fun t => y t i)) (hz : ∀ i, CP (fun t => z t i)) : Described (fun t => selected D (y t) (z t)) := by
  have h (i : Fin (n+a)) := (complex_poly hy (A.eqs i)).eqv (complex_poly hz (A.targets D.center D.ρ D.order i))
  exact (ball hy D.center D.radius).both ((Described.all h).of_iff fun _ => funext_iff.symm)

/-- An arbitrary semialgebraic coefficient relation is allowed.
It may map several base points to the same parameter. -/
def related (U : Set (RealSpace (k+(j+j)))) (x : RealSpace k) (y : Space j) := Fin.append x (Grid.split y) ∈ U

def domain (U : Set (RealSpace (k+(j+j)))) := {x | ∃ y, related U x y}

abbrev Sheet.aux (P : Sheet j v) (k : ℕ) := k+((P.n+P.a)+(P.n+P.a))

def Sheet.source (P : Sheet j v) (U : Set (RealSpace (k+(j+j)))) :=
  {w : RealSpace (P.aux k) | Grid.join w ∈ P.chart.good ∧ related U (initial w) (P.base (Grid.join w))}

namespace Patch

variable (T : Patch j v) (U : Set (RealSpace (k+(j+j))))

abbrev width (k : ℕ) := T.P.aux k + (T.P.n+T.P.n)

def incidence : Set (RealSpace (T.width k)) :=
  {w | related U (initial (initial w)) (T.P.base (Grid.join (initial w))) ∧
    selected T.D (Grid.join (initial w)) (Grid.join w)}

theorem test (hU : Described (· ∈ U)) : Described (· ∈ T.incidence U) := by
  have hu := Tuple.copy (Copy.left (T.P.aux k) (T.P.n+T.P.n))
  have hy := join_poly hu
  have hz := join_poly (Tuple.copy (Copy.refl (T.width k)))
  have hx := Tuple.copy ((Copy.left k ((T.P.n+T.P.a)+(T.P.n+T.P.a))).comp (Copy.left (T.P.aux k) (T.P.n+T.P.n)))
  exact (Semi.pull hU hx (fun i => Semi.fraction hy (T.P.map i))).both (selected_test T.D hy hz)

theorem budget (hU : Described (· ∈ U)) : ∃ D, FiberDescent.SignBudget id (T.incidence U) D :=
  ⟨_,Tests.budget (T.test U hU).choose_spec⟩

theorem incidence_iff {w : RealSpace (T.width k)} (hz : Grid.join w ∈ regularDisc T.P.n T.D.s 1) :
    w ∈ T.incidence U ↔ initial w ∈ T.P.source U ∧ T.D.lift (Grid.join w) = Grid.join (initial w) := by
  have hh := Affine.Model.to_large T.D (by norm_num) hz
  simp only [incidence,mem_ofPred_eq,Sheet.source,selected_iff _ _ hh.1]
  exact ⟨fun ⟨h,he⟩ => ⟨⟨he.symm ▸ T.D.into_good hh,h⟩,he.symm⟩,fun ⟨⟨_,h⟩,he⟩ => ⟨h,he.symm⟩⟩

end Patch

end Inc

/-!
## Definable readout after a meromorphic change of frame
-/

section Read

open Matrix Exponential SharpLN.LN SharpLN.Filtration Boxes AlgebraicChart Horizontal Cycles Volumes
open Stokes.Description
open Converse (Scalar Def)
open Cyclic (CP)

variable {j v k d a m n l r : ℕ}

theorem pull_def {L : Assignment} {f : RealSpace m → RealSpace n} (hf : ∀ i, Scalar (fun z => f z i))
    {S : Set (RealSpace n)} (hS : Def L S) : Def L (f ⁻¹' S) := by
  have h := (Def.signs L (Cyclic.scalar_graph hf).choose_spec).inter (hS.copy (Copy.right m n))
  have he : f ⁻¹' S = {x | ∃ y, Fin.append x y ∈ mapGraph univ f ∩ suffix ⁻¹' S} := by
    ext x
    simp [mapGraph]
  rw [he]
  exact Def.exists_append h

theorem Semi.action {x : RealSpace m → Space a} {y : RealSpace m → Space r} (hx : ∀ i, CP (fun z => x z i))
    (hy : ∀ i, Semi (fun z => y z i)) (q : Fin l → Fin r → Fraction a) (i : Fin l) :
    Semi (fun z => (values q (x z) *ᵥ y z) i) :=
  Semi.sum fun k => (Semi.fraction hx (q i k)).mul (hy k)

namespace Sheet

variable (P : Sheet j v)

def outputMap (w : RealSpace ((P.aux k+d)+(P.l+P.l))) : RealSpace ((k+d)+(v+v)) :=
  let z : RealSpace (P.aux k+d) := initial w
  let t : RealSpace (P.aux k) := initial z
  Fin.append (Fin.append (initial t) (suffix z)) (Grid.split (P.readout (Grid.join t) (Grid.join w)))

theorem output_at (x : RealSpace (P.aux k)) (y : RealSpace d) (u : Space P.l) :
    P.outputMap (Fin.append (Fin.append x y) (Grid.split u)) =
      Fin.append (Fin.append (initial x) y) (Grid.split (P.readout (Grid.join x) u)) := by
  simp only [outputMap,initial_append,suffix_append,Grid.join_split]

theorem output_scalar (i : Fin ((k+d)+(v+v))) : Scalar (fun w => P.outputMap (k := k) (d := d) w i) := by
  have hw := Copy.left (P.aux k+d) (P.l+P.l)
  have ht := (Copy.left (P.aux k) d).comp hw
  have hx := (Copy.left k ((P.n+P.a)+(P.n+P.a))).comp ht
  have hy := (Copy.right (P.aux k) d).comp hw
  have hu := join_poly (Tuple.copy ht)
  have hc := join_poly (Tuple.copy (Copy.refl ((P.aux k+d)+(P.l+P.l))))
  have hv := Semi.action hu (Semi.action hu (fun z => Semi.of_poly (hc z)) P.frame.recover) P.output
  unfold outputMap
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact Scalar.poly (Tuple.copy (hx.append hy) i)
  | right i =>
    simp only [Fin.append_right]
    exact Semi.split hv i

theorem output_def {L : Assignment} {S : Set (RealSpace ((k+d)+(v+v)))} (h : Def L S) :
    Def L (P.outputMap ⁻¹' S) := pull_def (P.output_scalar (k := k) (d := d)) h

end Sheet

end Read

end
end SharpPeriods.Bundle
