module

public import PeriodMixedInverseImage.Theorem

@[expose] public section

/-!
# A regular equation is an analytic coordinate at every smooth zero
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Open Euclidean coordinates on the smooth analytic base
-/

section n0partial

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes Classical Topology
variable {X : Schemes.Space} {M : X.left.Modules} (C : Chart M)
  (s : C.Pieces) (D : (C.part s).Disc) (b : ℝ) (hb : ball 0 b ⊆ Etale.zone D)

theorem path_eq {z : Space C.n} (hz : z∈Etale.zone D) : C.coord s D (C.path s D z) = z := by
  rw [Chart.coord,Chart.path,comp_apply,comp_apply,C.loc_enter s (C.part_sub s (Etale.back_into D hz)),Etale.input_back D hz]

def chart : OpenPartialHomeomorph (Schemes.Point X) (Space C.n) where
  toFun := C.coord s D
  invFun := C.path s D
  source := C.region s D b
  target := ball 0 b ∩ (C.path s D ⁻¹' C.region s D b)
  map_source' x hx := ⟨hx.2.2.2,show C.path s D (C.coord s D x) ∈ C.region s D b from by rw [C.inverse s D b hx];exact hx⟩
  map_target' _ hx := hx.2
  left_inv' _ hx := C.inverse s D b hx
  right_inv' _ hx := path_eq C s D (hb hx.1)
  continuousOn_toFun _ hx := ((Etale.input_analytic D _).continuousAt.comp (C.loc_cont hx.1)).continuousWithinAt
  continuousOn_invFun _ hx := (C.path_cont s D (hb hx.1)).continuousWithinAt
  open_source := C.open_region s D b
  open_target := isOpen_iff_mem_nhds.mpr fun _ hx =>
    inter_mem (isOpen_ball.mem_nhds hx.1) ((C.path_cont s D (hb hx.1)) ((C.open_region s D b).mem_nhds hx.2))

end n0partial

/-!
## Straightening one coordinate by the inverse function theorem
-/

section n0ift

open scoped Classical
variable {n : ℕ} (i : Fin n) (g : Space n → ℂ) (x : Space n)
def replace (w : Space n) (j : Fin n) := if j=i then g w else w j

theorem straighten (h : AnalyticAt ℂ g x) (hp : fderiv ℂ g x (Pi.single i 1) ≠ 0) :
    ∃ e : OpenPartialHomeomorph (Space n) (Space n),x∈e.source ∧ ∀ w, e w i = g w := by
  let A := fderiv ℂ g x
  let B : Space n →L[ℂ] Space n := ContinuousLinearMap.pi fun j => if j=i then A else ContinuousLinearMap.proj j
  have hd : HasStrictFDerivAt (replace i g) B x := by
    apply hasStrictFDerivAt_pi.mpr
    intro j
    change HasStrictFDerivAt (fun w => if j=i then g w else w j) (if j=i then A else ContinuousLinearMap.proj j) x
    by_cases e : j=i
    · simp only [ite_eq_left e];exact h.hasStrictFDerivAt
    simp only [ite_eq_right e];exact (ContinuousLinearMap.proj j : Space n →L[ℂ] ℂ).hasStrictFDerivAt
  have hi : Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun v hv => ?_
    have he : v = v i • Pi.single i 1 := by
      funext j
      by_cases a : j=i
      · simp [a]
      have hj := congrFun hv j
      simpa [B,a] using hj
    have hj : A v = 0 := by simpa [B] using congrFun hv i
    rw [he,map_smul,smul_eq_mul] at hj
    rw [he,(mul_eq_zero.mp hj).resolve_right hp,zero_smul]
  let e := ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hi))
  have he : HasStrictFDerivAt (replace i g) e.toContinuousLinearMap x := hd
  exact ⟨he.toOpenPartialHomeomorph _,he.mem_toOpenPartialHomeomorph_source,fun _ => ite_eq_left rfl⟩

end n0ift

/-!
## A regular equation is an analytic coordinate at every smooth zero
-/

section n0normal

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Schemes Classical Topology
def RegularAt {S : Type} [TopologicalSpace S] (g : S → ℂ) (x : S) :=
  ∃ (n : ℕ) (i : Fin n) (e : OpenPartialHomeomorph S (Space n)),
    x∈e.source ∧ ∀y∈e.source, e y i = g y

variable {X : Schemes.Space} [Smooth X.hom] (M : X.left.Modules)
  [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  (V : Op X) (g : Op.ring V) {x : Schemes.Point X} (hx : x∈Op.locus V)

include M hx in
theorem regular (d : Derivation ℂ (Op.ring V) (Op.ring V)) (hd : Op.value V (d g) x ≠ 0) :
    RegularAt (Op.value V g) x := by
  obtain ⟨C,hc,h⟩ := shrink M V.val _ hx
  let a := Op.res V C.U h g
  let δ := Op.prolong V C.U h d
  have ha : Op.value C.U (δ a) x ≠ 0 := by
    change Op.value C.U (Op.prolong V C.U h d (Op.res V C.U h g)) x ≠ 0
    rw [Op.related,Op.value_res _ _ h _ hc]
    exact hd
  obtain ⟨i,hi⟩ : ∃i,Op.value C.U (C.d i a) x ≠ 0 := by
    by_contra! eq
    let p := Op.char C.U hc
    let f : Derivation ℂ C.ring C.ring →ₗ[C.ring] C.ring :=
      { toFun := fun θ => θ a, map_smul' _ _ := rfl,map_add' _ _ := rfl }
    apply ha
    rw [Op.value_eq _ _ hc]
    change p (f δ)=0
    rw [Fields.expand C.coordinates δ,map_sum,map_sum]
    exact Finset.sum_eq_zero fun i _ => by
      change p (δ (C.t i) * C.d i a) = 0
      rw [map_mul,show p (C.d i a)=0 from (Op.value_eq C.U _ hc).symm.trans (eq i),mul_zero]
  obtain ⟨s,D,b,hb,hb',h₀,_,hc',_⟩ := C.near x hc univ univ_mem
  have hD := hb' (mem_ball_self hb)
  let F := Op.value C.U a ∘ C.path s D
  have ht : fderiv ℂ F 0 (Pi.single i 1) ≠ 0 := by
    rw [show fderiv ℂ F 0 (Pi.single i 1) = _ from C.tangent s D hD i a,h₀]
    exact hi
  obtain ⟨e,he,he'⟩ := straighten i F 0 ((C.probe s D hD).analytic C.U (C.mem s _) a) ht
  let q := chart C s D b hb'
  have hx' : q x = 0 := (congrArg (C.coord s D) h₀.symm).trans (path_eq C s D hD)
  refine ⟨C.n,i,q.trans e,⟨hc',show q x∈e.source from hx'.symm ▸ he⟩,fun y hy => ?_⟩
  change e (q y) i = _
  rw [he']
  change Op.value C.U a (C.path s D (C.coord s D y)) = _
  rw [C.inverse s D b hy.1]
  exact Op.value_res V _ h _ hy.1.1

include M hx in
theorem transverse (hg : TransverseSpecialization.Transverse g) (hz : Op.value V g x=0) :
    RegularAt (Op.value V g) x := by
  obtain ⟨d,c,hc⟩ := hg
  apply regular M V g hx d
  rw [Op.value_eq _ _ hx,hc,map_add,map_one,map_mul,←Op.value_eq V g hx,hz,mul_zero,add_zero]
  exact one_ne_zero

end n0normal

end
end SharpPeriods.TransverseBetti
