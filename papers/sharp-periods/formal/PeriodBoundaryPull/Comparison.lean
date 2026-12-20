module

public import PeriodBoundaryFlag.Theorem
public import PeriodBoundaryPull.Parameter
public import PeriodBoundaryRegular.Gauge

@[expose] public section

/-!
# A basis for any normalized lattice and the exact unipotent condition
-/

namespace SharpPeriods.BoundaryPull

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Freeness tested on the actual lattice, independently of a choice of basis
-/

section d5strict

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
open BoundaryFlag (Flags act C1 lattice FreeGrades)
variable (P : Submodule O (Row K r)) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r))

def inside (L : Submodule K (Row K r)) := (L.restrictScalars O).comap P.subtype
def Strict := FreeGrades (inside P ∘ F) (inside P ∘ W)

theorem on_mem (L : Submodule K (Row K r)) (x : P) : x∈inside P L ↔ x.val∈L := Iff.rfl

theorem preserves {L : Type} [Field L] {s : ℕ} {F : ℤ→Submodule K (Row K r)} {W : Fin (l+1)→Submodule K (Row K r)}
    (f : Submodule K (Row K r) → Submodule L (Row L s)) (hm : Monotone f)
    (hb : f ⊥=⊥) (ht : f ⊤=⊤) (h : Flags F W) : Flags (f ∘ F) (f ∘ W) := by
  obtain ⟨hf,hw,⟨p,hp⟩,⟨q,hq⟩,h0,h1⟩ := h
  exact ⟨hm.comp_antitone hf,hm.comp hw,⟨p,(congrArg f hp).trans ht⟩,⟨q,(congrArg f hq).trans hb⟩,
    (congrArg f h0).trans hb,(congrArg f h1).trans ht⟩

variable {F W}
theorem flags (e : Row K r ≃ₗ[K] Row K r) (h : Flags F W) : Flags (act e ∘ F) (act e ∘ W) :=
  preserves (act e) (fun _ _ hx=>Submodule.map_mono hx) (Submodule.map_bot _)
    (by rw [act,Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]) h

theorem Change.flags (p : Change) (h : Flags F W) : Flags (p.space ∘ F) (p.space ∘ W) := by
  apply preserves _ (BoundaryFlag.extends_le _) _ (BoundaryFlag.extend_top _) h
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl,rfl⟩
  exact map_zero _

variable {U : Sq K r} (hu : IsUnit U)
theorem restrict_eq (L : Submodule K (Row K r)) :
    inside (domain U) L = act (coordinates U hu) (lattice O (act (right U hu) L)) := by
  ext y
  obtain ⟨x,rfl⟩ := (coordinates U hu).surjective y
  rw [on_mem,act,Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply]
  change _ ↔ embed r x ∈ act (right U hu) L
  rw [←coordinates_apply U hu x,act,Submodule.mem_map_equiv]
  change _ ↔ (right U hu).symm ((right U hu) _)∈L
  rw [LinearEquiv.symm_apply_apply]

theorem strict_iff (h : Flags F W) :
    Strict (domain U) F W ↔ C1 O (act (right U hu) ∘ F) (act (right U hu) ∘ W) := by
  let e := coordinates U hu
  let _ : Module.Finite O (domain U) := Module.Finite.of_surjective e.toLinearMap e.surjective
  rw [Strict,show inside (domain U)=act e ∘ lattice O ∘ act (right U hu) from funext (restrict_eq hu)]
  obtain ⟨f,w,⟨p,hp⟩,_,_,he⟩ := flags (right U hu) h
  simp only [Function.comp_apply] at hp he
  exact BoundaryFlag.conjugate e _ _ (fun _ _ j=>Submodule.comap_mono (f j)) (fun _ _ j=>Submodule.comap_mono (w j))
    ⟨p,by rw [Function.comp_apply,hp];exact Submodule.comap_top _⟩ (by rw [Function.comp_apply,he];exact Submodule.comap_top _)

end d5strict

/-!
## Invariance of the double grade under pullback and changes of horizontal presentation
-/

section d5inv

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
open BoundaryFlag (Flags act C1 lattice FreeGrades)
variable (P : Submodule O (Row K r)) (F : ℤ→Submodule K (Row K r)) (W : Fin (l+1)→Submodule K (Row K r))
variable {F W}
theorem Change.commutes (p : Change) {U : Sq K r} (hu : IsUnit U) (L : Submodule K (Row K r)) :
    act (right _ (p.map_unit hu)) (p.space L) = p.space (act (right U hu) L) := by
  let e := right U hu
  let f := right _ (p.map_unit hu)
  let a := BoundaryFlag.rows p.field.toRingHom r
  have he (x) : f (a x)=a (e x) := (rows_vec p.field.toRingHom x U).symm
  change (Submodule.span K (a '' (L : Set _))).map f.toLinearMap = Submodule.span K (a '' (act e L : Set _))
  rw [Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨e y,⟨y,hy,rfl⟩,(he y).symm⟩
  rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨a y,⟨y,hy,rfl⟩,he y⟩

theorem Change.strict (p : Change) {U : Sq K r} (hu : IsUnit U) (h : Flags F W) :
    Strict (domain U) F W ↔ Strict (domain (U.map p.field)) (p.space ∘ F) (p.space ∘ W) := by
  rw [strict_iff hu h,strict_iff (p.map_unit hu) (p.flags h)]
  let e := right U hu
  let a := act (right _ (p.map_unit hu))
  have he : a ∘ p.space = p.space ∘ act e := funext (p.commutes hu)
  change _ ↔ C1 O ((a ∘ p.space) ∘ F) ((a ∘ p.space) ∘ W)
  rw [he]
  obtain ⟨hf,hw,hp,_,_,hq⟩ := BoundaryPull.flags e h
  exact p.invariant _ _ hf hw hp hq

theorem act_comp {U V : Sq K r} (hu : IsUnit U) (hv : IsUnit V) :
    act (right (U*V) (hu.mul hv)) = act (right V hv) ∘ act (right U hu) := by
  funext L
  simp only [Function.comp_apply,act,←Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  exact fun x=>(vecMul_vecMul x U V).symm

theorem strict_gauge {U V : Sq K r} (hu : IsUnit U) (hv : IsUnit V) (h : Flags F W) :
    Strict (domain (U*V)) F W ↔ Strict (domain V) (act (right U hu) ∘ F) (act (right U hu) ∘ W) := by
  rw [strict_iff (hu.mul hv) h,strict_iff hv (flags (right U hu) h),act_comp hu hv]
  rfl

variable {A B : ℂ → Sq ℂ r} {a b : ℝ} {E : Disc.LogSolution A a} {D : Disc.LogSolution B b}
  {S : Set ℚ} (L : Chart E S) (M : Chart D S)

theorem horizontal (hs : Separate S) {U : Sq K r} (hu : IsUnit U)
    (he : Horizontal L.coefficient M.coefficient U) (h : Flags F W) :
    Strict L.lattice F W ↔ Strict M.lattice (act (right U hu) ∘ F) (act (right U hu) ∘ W) := by
  have hm := domain_normal (H:=regular M.B) (hu.mul M.unit) (he.mul (M.equation M.coefficient_rep)) M.labels
  rw [←(L.unique hs L.coefficient_rep _).mp hm]
  exact strict_gauge hu M.unit h

theorem nilpotent (L : Chart E {0}) (p : Change) {Q : Submodule O (Row K r)}
    (hq : Normal (connection (p.apply L.coefficient)) {0} Q) (h : Flags F W) :
    Strict L.lattice F W ↔ Strict Q (p.space ∘ F) (p.space ∘ W) := by
  have hg := p.nilpotent (C:=regular L.B) L.unit (L.equation L.coefficient_rep) L.labels.nil
  rw [hq.unique hg zero_separate (Nearby.punctured prime.ne_zero).1]
  exact p.strict L.unit h

end d5inv

/-!
## A basis for any normalized lattice and the exact unipotent condition
-/

section d5normal

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
open Exponential
variable {A : Sq K r} {S : Set ℚ} {P : Submodule O (Row K r)}

theorem normal_frame (hs : Separate S) (h : Normal (connection A) S P) :
    ∃ (U : Sq K r) (C : Sq O r),IsUnit U ∧ Horizontal A (C.map inc) U ∧
      Labels S (C.map place.residue) ∧ P=domain U := by
  obtain ⟨H⟩ := BoundaryRegular.frame A P h.finite h.full h.tame.stable
  have ht : Horizontal (H.A.map inc) A H.F := Matrix.ext H.equation
  have hu : IsUnit H.F⁻¹ := isUnit_of_mul_isUnit_left
    ((nonsing_inv_mul H.F ((isUnit_iff_isUnit_det _).mp H.unit)).symm ▸ isUnit_one)
  obtain ⟨q,hq,he⟩ := h.tame
  have hz := (H.packet_iff q).mp he
  rw [BoundaryRegular.hol_origin] at hz
  have hb : Labels S (H.A.map origin) := ⟨q,hq,hz⟩
  exact ⟨H.F⁻¹,H.A,hu,ht.inv H.unit,hb,(normalized hu (ht.inv H.unit) hb hs P).mp h⟩

def Nil (A : Sq K r) (P : Submodule O (Row K r)) := Normal (connection A) {0} P

theorem Nil.same {Q : Submodule O (Row K r)} (h : Nil A P) (g : Nil A Q) : P=Q :=
  h.unique g zero_separate (Nearby.punctured prime.ne_zero).1

theorem Nil.change (h : Nil A P) (p : Change) :
    ∃ Q,Nil (p.apply A) Q ∧ ∀(F:ℤ→Submodule K (Row K r)) (W:Fin (l+1)→Submodule K (Row K r)),
      BoundaryFlag.Flags F W → (Strict P F W ↔ Strict Q (p.space ∘ F) (p.space ∘ W)) := by
  obtain ⟨U,C,hU,hC,hB,rfl⟩ := normal_frame zero_separate h
  exact ⟨_,p.nilpotent hU hC hB.nil,fun _ _ h=>p.strict hU h⟩

theorem unipotent {c : ℝ} {D : ℂ→Mat r} (G : Disc.LogSolution D c) (hD : Matches A D)
    (h : Nil A P) : (G.M-1)^r=0 := by
  obtain ⟨H⟩ := BoundaryRegular.frame A P h.finite h.full h.tame.stable
  obtain ⟨q,hq,hp⟩ := h.tame
  have h0 : Labels {0} (BoundaryRegular.hol H.A 0) := ⟨q,hq,(H.packet_iff q).mp hp⟩
  obtain ⟨a,_,F,he,_⟩ := H.gauge G hD
  have ht (b) (hb : (endo F.M).HasEigenvalue b) : b^1=1 := by
    rw [Disc.eigenvalue_iff_root,F.charpoly (BoundaryRegular.hol_continuous _),←Disc.eigenvalue_iff_root] at hb
    obtain ⟨x,hx,rfl⟩ := CurveTest.logarithm_eigenvalue hb
    obtain ⟨_,rfl,rfl⟩ := h0.spectrum x hx
    simp
  simpa only [he,pow_one] using power_unipotent ht

theorem iff_unipotent {c : ℝ} {D : ℂ→Mat r} (G : Disc.LogSolution D c) (hD : Matches A D)
    (h : BoundaryDisc.Controlled G) {k : ℕ} (hk : 0<k) :
    (∃ P,Nil ((power k hk).apply A) P) ↔ IsNilpotent (G.M^k-1) := by
  let U := BoundaryDisc.ramify G hk
  have hd := matches_power hk hD
  constructor
  · rintro ⟨P,hp⟩
    exact ⟨r,unipotent U hd hp⟩
  intro hg
  obtain ⟨L⟩ := zero_chart (h.ramify hk) hg
  exact ⟨_,L.normal hd⟩

def Accessible (A : Sq K r) := ∃(k:ℕ) (hk:0<k) (P:Submodule O (Row K r)),Nil ((power k hk).apply A) P
theorem accessible (h : Nearby.Regular (connection A)) : Accessible A := by
  let D := liftMat (RingHom.id K) A
  have hd : Matches A D := lift_rep _ _
  obtain ⟨c,hc⟩ := (CurveTest.small hd.analytic).exists
  obtain ⟨F⟩ := Disc.solution_on hc
  obtain ⟨hF,k,hk,hn⟩ := BoundaryRegular.controlled F hd h
  exact ⟨k,Nat.pos_of_ne_zero hk,(iff_unipotent F hd hF _).mpr hn⟩

end d5normal

end
end SharpPeriods.BoundaryPull
