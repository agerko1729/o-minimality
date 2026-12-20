module

public import PeriodBoundaryLattice.Meromorphic

@[expose] public section

/-!
# A rational annihilator of exact length for every full stable lattice
-/

namespace SharpPeriods.BoundaryRegular

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## The free frame of any stable full lattice over convergent germs
-/

section d4frame

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable (B : Sq K r)

def ops : Operators O (Row K r) Unit where
  op _ := operator B
  δ _ a := X*(derivative 0).op a
  leibniz _ a x := by
    rw [←IsScalarTower.algebraMap_smul K a,product]
    have hh : euler.op (inc a) = inc (X*(derivative 0).op a) := by rw [map_mul,←differential_inc];rfl
    rw [hh]
    simp only [IsScalarTower.algebraMap_smul]

theorem compatible : (connection B).Compatible (ops B) () := by
  have h (x : O) : X ∣ (ops B).δ () x := dvd_mul_right _ _
  refine ⟨rfl,h,fun _=>h _,fun _ a=>?_,fun _ _=>rfl⟩
  change X*(derivative 0).op (constant (a:ℂ))=0
  rw [show (derivative 0).op (constant (a:ℂ))=0 from partial_constant _ _,mul_zero]

/-- Rows of an integral basis in the original frame. -/
structure Frame (P : Submodule O (Row K r)) where
  F : Matrix (Fin r) (Fin r) K
  unit : IsUnit F
  A : Matrix (Fin r) (Fin r) O
  span : Submodule.span O (range fun i => F i) = P
  rule : ∀ j, (connection B).op (F j) = mix A (fun i => F i) j

theorem frame (P : Submodule O (Row K r)) (hp : P.FG) (hu : Nearby.Full X P)
    (hs : (connection B).Stable P) : Nonempty (Frame B P) := by
  let : Module.Finite O P := Module.Finite.of_fg hp
  suffices ∀ d, Module.Basis (Fin d) O P → Nonempty (Frame B P) from this _ (Module.finBasis O P)
  intro d b
  let F : Matrix (Fin d) (Fin r) K := P.subtype ∘ b
  have hi : LinearIndependent O (fun i => F i) := b.linearIndependent.map' P.subtype P.ker_subtype
  have he : Submodule.span O (range fun i => F i) = P := by
    rw [show (range fun i => F i) = P.subtype '' range b from range_comp ..,← Submodule.map_span,b.span_eq,
      Submodule.map_top,P.range_subtype]
  have hw : Submodule.span K (range fun i => F i) = ⊤ := span_field (R := O) (by
    rw [he];exact Nearby.span_of_full P prime.ne_zero hu)
  have hl : LinearIndependent K (fun i => F i) := (LinearIndependent.iff_fractionRing O K).mp hi
  have hr : d = r := by
    have hd := Module.finrank_eq_card_basis (Module.Basis.mk hl hw.ge)
    simpa using hd.symm
  subst d
  have hm (j) : ∃ a : Fin r → O, ∑ i, a i • F i = (connection B).op (F j) := by
    apply (Submodule.mem_span_range_iff_exists_fun O).mp
    rw [he]
    exact hs (b j).property
  choose A hA using hm
  obtain ⟨G,hG⟩ := recover_of_span F hw
  exact ⟨⟨F,isUnit_of_mul_isUnit_right (hG.symm ▸ isUnit_one),A,he,fun i => (hA i).symm⟩⟩

namespace Frame

variable {B} {P : Submodule O (Row K r)} (H : Frame B P)

theorem equation (i j : Fin r) :
    euler.op (H.F i j) + (H.F * B) i j = (H.A.map (algebraMap O K) * H.F) i j := by
  have h := congrFun (H.rule i) j
  simp only [mix,Finset.sum_apply,Algebra.smul_def] at h
  exact h

theorem tame {q : List ℚ} (h : ∀ a b, X ∣ packet (connection B).constants H.A q a b) :
    (connection B).Tame P q := by
  rw [← H.span]
  exact (compatible B).tame_frame H.rule h

theorem divisible {q : List ℚ} (h : (connection B).Tame P q) (j k : Fin r) :
    X ∣ packet (connection B).constants H.A q j k := by
  let G := packet (connection B).constants H.A q
  have hi : LinearIndependent O (fun i => H.F i) :=
    (LinearIndependent.iff_fractionRing O K).mpr (Matrix.linearIndependent_rows_of_isUnit H.unit)
  have hk := (compatible B).frame_packet H.rule q j
  rw [H.span] at hk
  have hm := (lower P X).sub_mem (h.factors (H.span ▸ Submodule.subset_span (mem_range_self j))) hk
  rw [sub_sub_cancel] at hm
  obtain ⟨x,hx,he⟩ := hm
  have hy : x ∈ Submodule.span O (range fun i => H.F i) := H.span.symm ▸ hx
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun O).mp hy
  have hz : ∑ i, (G j i - X*v i) • H.F i = 0 := by
    simp only [sub_smul,mul_smul,Finset.sum_sub_distrib,← Finset.smul_sum,hv]
    exact sub_eq_zero.mpr he.symm
  exact ⟨v k,sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ hz k)⟩

end Frame

end d4frame

/-!
## A rational annihilator of exact length for every full stable lattice
-/

section d4analytic

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable {A : Sq K r} {P : Submodule O (Row K r)}

def hol (A : Sq O r) (z : ℂ) : Sq ℂ r := fun i j=>eval (A i j) z

theorem hol_match (C : Sq O r) : Matches (C.map inc) (hol C) := fun _ _=>Rep.regular _
theorem hol_continuous (C : Sq O r) : ContinuousAt (hol C) 0 :=
  continuousAt_pi.mpr fun _ => continuousAt_pi.mpr fun _ => (eval_analytic _).continuousAt
theorem hol_origin (C : Sq O r) : hol C 0 = C.map origin := Matrix.ext (fun _ _=>eval_origin _)

namespace Frame

variable (H : Frame A P)

theorem packet_iff (q : List ℚ) :
    (connection A).Tame P q ↔ factors (RingHom.id ℂ) (hol H.A 0) q = 0 := by
  rw [hol_origin,←map_packet origin (connection A).constants]
  constructor
  · intro h;ext i j;exact (place.divides _).mpr (H.divisible h i j)
  intro h
  refine H.tame fun i j => (place.divides _).mp ?_
  exact congrArg (fun M : Sq ℂ r=>M i j) h

variable {D : ℂ → Sq ℂ r} {c : ℝ} (F : Disc.LogSolution D c) (hd : Matches A D)
include hd

theorem gauge : ∃a≤c,∃G : Disc.LogSolution (hol H.A) a, G.M=F.M ∧
    ∀ w, w.re<a → F.Y w = liftMat (RingHom.id K) H.F⁻¹ (Complex.exp w) * G.Y w := by
  let U := liftMat (RingHom.id K) H.F
  let V := liftMat (RingHom.id K) H.F⁻¹
  have hU : Matches H.F U := lift_rep _ _
  have hV : Matches H.F⁻¹ V := lift_rep _ _
  have hl := (hV.mul hU).observe RepMat.one (nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp H.unit))
  have he : H.F.map euler.op + H.F*A = H.A.map inc * H.F := Matrix.ext H.equation
  have hz := (hU.deriv.add (hU.mul hd)).observe ((hol_match H.A).mul hU) he
  obtain ⟨a,ha,hu,hv,hw⟩ := ((eventually_le_atBot c).and ((small hl).and ((small hU.analytic).and (small hz)))).exists
  change ∀z:ℂ, z≠0 → ‖z‖<Real.exp a → V z*U z=1 at hu
  have hunit z hn ht := isUnit_of_mul_isUnit_right ((hu z hn ht).symm ▸ isUnit_one)
  let G := (F.restrict ha).gauge U _ hunit (fun z hn ht i j=>(hv z hn ht i j).differentiableAt.hasDerivAt) hw
  refine ⟨a,ha,G,rfl,fun w hh=>?_⟩
  change F.Y w = V _ * (U _ * F.Y w)
  rw [←mul_assoc,hu _ (Complex.exp_ne_zero _) (by rwa [Complex.norm_exp,Real.exp_lt_exp]),one_mul]

include H in
theorem exponents (h : Exponential.QuasiUnipotent F.M) : ∃ q : List ℚ,q.length=r ∧ (connection A).Tame P q := by
  obtain ⟨_,_,G,he,_⟩ := H.gauge F hd
  obtain ⟨q,hq,hf⟩ := G.factors (hol_continuous _) (he.symm ▸ h)
  exact ⟨q,hq,(H.packet_iff q).mpr hf⟩

end Frame

theorem controlled {D : ℂ → Sq ℂ r} {c : ℝ} (F : Disc.LogSolution D c) (hd : Matches A D)
    (h : Nearby.Regular (connection A)) : BoundaryDisc.Controlled F ∧ Exponential.QuasiUnipotent F.M := by
  obtain ⟨Q,q,hq,hu,ht⟩ := h
  obtain ⟨H⟩ := frame _ _ hq hu ht.stable
  obtain ⟨a,ha,G,he,hg⟩ := H.gauge F hd
  refine ⟨⟨a,ha,_,_,hol_continuous _,fun _ _=>(fn_rep _).meromorphic,G,he,hg⟩,?_⟩
  rw [←he,CurveTest.spectrum_iff G (hol_continuous _)]
  exact Exponential.rational_of_factors ((H.packet_iff q).mp ht)

theorem exponents (h : Nearby.Regular (connection A)) (hp : P.FG) (hu : Nearby.Full X P)
    (hs : (connection A).Stable P) : ∃q : List ℚ, q.length=r ∧ (connection A).Tame P q := by
  let D := liftMat (RingHom.id K) A
  have hd : Matches A D := lift_rep _ _
  obtain ⟨c,hc⟩ := (small hd.analytic).exists
  obtain ⟨F⟩ := Disc.solution_on hc
  obtain ⟨H⟩ := frame A P hp hu hs
  exact H.exponents F hd (controlled F hd h).2

end d4analytic

end
end SharpPeriods.BoundaryRegular
