module

public import PeriodSpecializationRelative.Unique

@[expose] public section

/-!
# Intrinsic specialization on a smooth affine ring
-/

namespace SharpPeriods.SpecializationRelative

open Set Function AlgebraicBundleGrowth

set_option autoImplicit false

noncomputable section

/-!
## The Laurent graph acts by intrinsic differential operators
-/

section rAction

variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))
variable (g : R)

abbrev graph := SpecializationLaurent.graph D g

theorem rise (v : Jet R) : WeylExtension.up ℂ R v = up R R v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g]
  | single j a => rw [WeylExtension.up_single,raise]

theorem fall (v : Jet R) : WeylExtension.down ℂ R v = down R R v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g]
  | single j a => rw [WeylExtension.down_single,lower,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]

theorem scale (v : Jet R) : SpecializationLaurent.scalar g v = g • v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h e => rw [map_add,smul_add,h,e]
  | single j a => rw [SpecializationLaurent.scalar,WeylExtension.lift_single,Finsupp.smul_single];rfl

theorem act_t (v : Jet R) : (graph D g).x 0 v = target R g v := by
  change SpecializationLaurent.scalar g v - WeylExtension.down ℂ R v = _
  rw [multiply,scale,fall]

theorem act_d (v : Jet R) : (graph D g).d 0 v = up R R v := rise v

theorem act_x (j : Fin n) (v : Jet R) : (graph D g).x j.succ v = D.x j • v := scale _ v

theorem act_field (j : Fin n) (v : Jet R) : (graph D g).d j.succ v = along (scalar R) g (D.component j) v := by
  change WeylExtension.lift (D.component j).toLinearMap v +
    WeylExtension.up ℂ R (SpecializationLaurent.scalar (-(D.component j) g) v) = _
  rw [rise,scale,map_smul,neg_smul,← sub_eq_add_neg]
  change _ = Finsupp.mapRange.addMonoidHom ((scalar R).apply (D.component j)) v - _
  congr 1
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h e => rw [map_add,map_add,h,e]
  | single j a => rw [WeylExtension.lift_single];exact (Finsupp.mapRange_single (hf := map_zero _)).symm

theorem act_step (a : ℚ) (v : Jet R) : SpecializationNearby.step (graph D g) a v = step R g a v := by
  rw [← translates,SpecializationNearby.step,SpecializationNearby.step,SpecializationRoots.eval,
    SpecializationRoots.eval,SpecializationEuler.euler,SpecializationEuler.euler,Module.End.mul_apply,act_d,act_t]
  rfl

theorem act_nil (a : ℚ) (k : ℕ) (v : Jet R) :
    (SpecializationNearby.step (graph D g) a ^ k) v = (step R g a ^ k) v := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,act_step]

end rAction

/-!
## The span over all base functions
-/

section rExpand

variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))
variable (g : R)

theorem fields (d : Derivation ℂ R R) (v : Jet R) :
    along (scalar R) g d v = ∑ i, d (D.x i) • (graph D g).d i.succ v := by
  ext j
  simp only [Finsupp.finsetSum_apply,Finsupp.smul_apply,act_field,apply_along,smul_eq_mul]
  change d (v j) - d g * up R R v j = ∑ i, d (D.x i) *
    ((D.frame i).op (v j) - (D.frame i).op g * up R R v j)
  rw [D.rule d (v j),D.rule d g,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [smul_eq_mul]
  ring

theorem restrict {U : Submodule R (Jet R)} (hu : Stable (scalar R) g U) :
    SpecializationOperators.Stable (SpecializationCanonical.zero (graph D g)) (U.restrictScalars ℂ) := by
  rintro f (rfl | rfl | ⟨i|i,rfl⟩) v hv
  · change (graph D g).x 0 v ∈ U
    rw [act_t]
    exact hu.t hv
  · change (SpecializationInitial.normal (graph D g) ℂ).X ((graph D g).x 0 v) ∈ U
    rw [SpecializationInitial.deriv,act_d,act_t]
    exact U.neg_mem (hu.E hv)
  · change (graph D g).x i.succ v ∈ U
    rw [act_x]
    exact U.smul_mem _ hv
  change (graph D g).d i.succ v ∈ U
  rw [act_field]
  exact hu.fields _ hv

variable {D g} (A : SpecializationCanonical.KM (graph D g))

def span (a : ℚ) := Submodule.span R (A.V a : Set (Jet R))

theorem finite (a : ℚ) : Finite (scalar R) g (span A a) := by
  obtain ⟨c,hc,h⟩ := A.coherent a
  refine ⟨c,fun _ hv => Submodule.subset_span (hc _ hv),fun S hs he => Submodule.span_le.mpr ?_⟩
  exact h _ (restrict D g hs) he

theorem maps {a b : ℚ} {L : Module.End R (Jet R)}
    (h : MapsTo L (A.V a) (A.V b)) : MapsTo L (span A a) (span A b) :=
  show span A a ≤ (span A b).comap L from Submodule.span_le.mpr (fun _ hv => Submodule.subset_span (h hv))

theorem shifted (a : ℚ) : MapsTo (target R g) (span A a) (span A (a+1)) :=
  maps A (fun v hv => by rw [← act_t D]; exact A.toPreV.x a hv)

theorem derivative (a : ℚ) : MapsTo (up R R) (span A a) (span A (a-1)) :=
  maps A (fun v hv => by rw [← act_d D g]; exact A.toPreV.d a hv)

end rExpand

/-!
## Intrinsic specialization on a smooth affine ring
-/

section rWrap

variable {R : Type} [CommRing R] [Algebra ℂ R] {n : ℕ} (D : Coframe.Coordinates ℂ R (Fin n))
variable (g : R)
variable {D g} (A : SpecializationCanonical.KM (graph D g))

theorem decreasing : Antitone (span A) := fun _ _ h => Submodule.span_mono (A.decreasing h)

theorem stability (a : ℚ) : Stable (scalar R) g (span A a) := by
  refine ⟨fun _ hv => decreasing A (by linarith) (shifted A a hv),?_,?_⟩
  · intro v hv
    have hm := derivative A _ (shifted A a hv)
    rwa [add_sub_cancel_right] at hm
  intro d v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    rw [fields D]
    refine (span A a).sum_mem (fun i _ => (span A a).smul_mem _ (Submodule.subset_span ?_))
    exact SpecializationGrades.tangent A a (.inr i) _ hv
  | zero => simp
  | add _ _ _ _ h g => rw [map_add];exact (span A a).add_mem h g
  | smul r v hv h =>
    rw [leibniz]
    exact (span A a).add_mem ((span A a).smul_mem _ hv) ((span A a).smul_mem _ h)

theorem bound (a : ℚ) : ∃ (b : ℚ) (k : ℕ), a < b ∧ MapsTo (step R g a ^ k) (span A a) (span A b) := by
  obtain ⟨k,hk⟩ := SpecializationNearby.uniform A a
  obtain ⟨b,hb,e⟩ := SpecializationGrades.higher_step A a
  rw [e] at hk
  exact ⟨b,k,hb,maps A (fun v hv => by rw [← act_nil D]; exact hk hv)⟩

def extend : KM (scalar R) g where
  V := span A
  decreasing := decreasing A
  exhaustive v := by obtain ⟨a,ha⟩ := A.exhaustive v; exact ⟨a,Submodule.subset_span ha⟩
  m := A.grid.m
  pos := A.grid.positive
  grid j a h := Submodule.span_mono (A.grid.next j a h)
  coherent := finite A
  stable := stability A
  x := shifted A
  d := derivative A
  positive a ha := Submodule.span_le.mpr fun v hv => by
    obtain ⟨w,hw,he⟩ := A.positive a ha hv
    exact ⟨w,Submodule.subset_span hw,(act_t D g w).symm.trans he⟩
  nil a v hv := by obtain ⟨b,k,hb,h⟩ := bound A a; exact ⟨b,k,hb,h hv⟩

variable (D g)
def structureSheaf [Algebra.Smooth ℂ R] := extend (SpecializationLaurent.canonical D g)

end rWrap

end
end SharpPeriods.SpecializationRelative
