module

public import PeriodSaitoJoint.System

@[expose] public section

/-!
# A common ramification for the finite comparison family
-/

noncomputable section

namespace SharpPeriods.SaitoJoint

open Set Function Filter AlgebraicGeometry GeometricPeriods
open MixedProducts (Generates Separates To From)
open SaitoDetection (domain frame coordinates Morphism Compares)
open SaitoDegree (data)
open BoundaryInvariance (Frame pointOf)
open BoundaryProjection.Map (Relates)
open RelativeBetti.Monodromy (upper punctured)
open RelativeBetti.DiscMonodromy (Near Meromorphic)
open Schemes (Space Point)
open scoped Classical Topology BigOperators Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {ι : Type} [Fintype ι] {r c : ℝ}
  (x : C(punctured r,Point S)) {e : ℕ} {he : 0<e} {z : ℂ}

variable (A : System S) (B : ι → System S)
  (u : Frame A.D c) (v : ∀i,Frame (B i).D c)
  (U : u.Chart he {0}) (Y : ∀i,(v i).Chart he {0})

open RelativeBetti.Monodromy (positive exponent)
theorem multiple (p : exponent u.r ∣ e) : Nonempty (u.Chart he {0}) := by
  obtain ⟨w,rfl⟩ := p
  refine BoundaryRegular.unipotent _ (BoundaryMixed.rational A.D _) u.Y _ ?_
  rw [pow_mul]
  exact ⟨_,AdmissibleLog.power_nil (BoundaryTransport.uniform_bound A.D u.C u.A u.Y) _⟩

theorem common : ∃(e : ℕ)(p : 0<e), Nonempty (u.Chart p {0}) ∧ Nonempty (∀i,(v i).Chart p {0}) := by
  let e := exponent u.r * ∏ i,exponent (v i).r
  have h : 0<e := mul_pos (positive _) (Finset.prod_pos fun i _ => positive (v i).r)
  have t (i) : exponent (v i).r ∣ e :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => exponent (v j).r) (Finset.mem_univ i)) _
  exact ⟨e,h,multiple A u (dvd_mul_right _ _),⟨fun i => (multiple (B i) (v i) (t i)).some⟩⟩

def path (z : ℂ) : Path z (z+1) where
  toFun := fun t => z+(t.val:ℂ)
  continuous_toFun := continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
  source' := by simp
  target' := by simp

theorem stays (p : z∈Hodge.upper) : upper (path z) := by
  intro i;change 0<(z+(i.val:ℂ)).im;simpa [Hodge.upper] using p

omit [Fintype ι] in
theorem identifies (w : ∀i,Relates u (v i)) (t : z∈Hodge.upper) :
    (fun i => domain (v i) z)=(fun _ => domain u z) := by
  funext i
  exact (w i (Complex.exp (AlgebraicBundle.Arc.logCoord c z))
    ⟨Complex.exp_ne_zero _,by rw [Complex.norm_exp,Real.exp_lt_exp];exact AlgebraicBundle.Arc.left t⟩).symm


end SharpPeriods.SaitoJoint
