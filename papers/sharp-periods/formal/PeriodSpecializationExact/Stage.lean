module

public import PeriodSpecializationExact.Positive

@[expose] public section

/-!
# Tangential fields act on every supported graph grade
-/

namespace SharpPeriods.SpecializationExact

open SharpPeriods.Lattice Nearby Specialization SpecializationSmooth Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## Supported sections of the graph at every rational grade
-/

section Grade

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N} (G : Graph E) (a : ℚ)

abbrev more := plus G.V G.decreasing a

/-- Graph sections of finite normal order at grade a. -/
def grade : Submodule R (Jets N ⧸ more G a) := (G.V a ⊓ finiteJets R N).map (more G a).mkQ

/-- Sections over the hypersurface via Kashiwara's kernel construction. -/
def stage : Submodule R (Jets N ⧸ more G a) :=
  grade G a ⊓ LinearMap.ker (E.t • (LinearMap.id : (Jets N ⧸ more G a) →ₗ[R] (Jets N ⧸ more G a)))

theorem stage_one : stage G 1 = SpecializationSmooth.nearby G := rfl

def representative : G.source a →ₗ[R] stage G a :=
  LinearMap.codRestrict _ (((more G a).mkQ.comp (Jets.base R N)).domRestrict (G.source a)) (fun x => by
    refine ⟨⟨_,⟨x.prop,⟨0,fun i hi => ite_eq_right (Nat.ne_of_gt hi)⟩⟩,rfl⟩,?_⟩
    change E.t • (more G a).mkQ (Jets.base R N x.val) = 0
    rw [← map_smul,← map_smul,← Jets.target_base]
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,lt_add_one _,G.shift a x.prop⟩)

theorem representative_val (x : G.source a) :
    (representative G a x).val = (more G a).mkQ (Jets.base R N x.val) := rfl

theorem representative_zero (h : G.Admissible) (x : G.source a) :
    representative G a x = 0 ↔ x.val ∈ upper (G.filtered h) a := by
  rw [← Subtype.val_inj,representative_val]
  exact Submodule.Quotient.mk_eq_zero _

end Grade

/-!
## Normal-order reduction on the supported graph grades
-/

section Trim

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N} (G : Graph E) (a : ℚ)

theorem trim {x : Jets N} (hx : x ∈ G.V a) (he : E.t • (more G a).mkQ x = 0) (k : ℕ) :
    (more G a).mkQ (Jets.trim G.D k x) = (more G a).mkQ x := by
  have hg : E.t • x ∈ more G a := (Submodule.Quotient.mk_eq_zero _).mp (by
    change (more G a).mkQ (E.t • x) = 0
    rw [map_smul,he])
  have ht : Jets.target E.t x ∈ more G a := ⟨_,lt_add_one _,G.shift a hx⟩
  have hm := (more G a).sub_mem hg ht
  rw [Jets.target_apply,sub_sub_cancel] at hm
  obtain ⟨b,hb,hw⟩ := hm
  have ha : (more G a).mkQ (Jets.along G.D (Jets.down R N x)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨b,hb,G.tangential b hw⟩
  rw [Jets.trim,map_add,map_smul,ha,smul_zero,add_zero]

theorem normal_order {x : Jets N} (hx : x ∈ G.V a) (he : E.t • (more G a).mkQ x = 0)
    {k : ℕ} (hk : Jets.degree x k) :
    ∃ y : G.source a, (representative G a y).val = (more G a).mkQ x := by
  induction k generalizing x with
  | zero =>
    rw [Jets.degree_zero (R := R) hk] at hx ⊢
    exact ⟨⟨x 0,hx⟩,rfl⟩
  | succ k ih =>
    have hu := trim G a hx he k
    rw [← hu]
    exact ih (G.trim_stable a k hx) (by rwa [hu]) (Jets.trim_degree G.D hk)

theorem representative_surj : Surjective (representative G a) := by
  rintro ⟨_,⟨⟨x,⟨hx,k,hk⟩,rfl⟩,he⟩⟩
  obtain ⟨y,hy⟩ := normal_order G a hx he hk
  exact ⟨y,Subtype.ext hy⟩

end Trim

/-!
## Tangential fields act on every supported graph grade
-/

section Acts

variable {R N : Type} [CommRing R] [AddCommGroup N] [Module R N] {E : EulerOp R N}
  (G : Graph E) (a : ℚ) (u : N →+ N) (h : Tangential G u)

include h in
theorem preserves : Set.MapsTo u (G.source a) (G.source a) := by
  intro x hx
  change Jets.base R N (u x) ∈ G.V a
  rw [← onJets_base]
  exact h a hx

def act : G.source a →+ G.source a :=
  (u.comp (G.source a).subtype.toAddMonoidHom).codRestrict _ (fun x => preserves G a u h x.prop)

def ambient : (Jets N ⧸ more G a) →+ (Jets N ⧸ more G a) :=
  induce (more G a) (onJets u) (fun _ ⟨b,hb,hx⟩ => ⟨b,hb,h b hx⟩)

theorem ambient_rep (x : G.source a) :
    ambient G a u h (representative G a x).val = (representative G a (act G a u h x)).val := by
  change (more G a).mkQ (onJets u (Jets.base R N x.val)) = (more G a).mkQ (Jets.base R N (u x.val))
  rw [onJets_base]

def action : stage G a →+ stage G a :=
  ((ambient G a u h).comp (stage G a).subtype.toAddMonoidHom).codRestrict _ (fun x => by
    obtain ⟨y,rfl⟩ := representative_surj G a x
    change ambient G a u h (representative G a y).val ∈ stage G a
    rw [ambient_rep]
    exact Subtype.prop _)

theorem action_rep (x : G.source a) :
    action G a u h (representative G a x) = representative G a (act G a u h x) :=
  Subtype.ext (ambient_rep G a u h x)

end Acts

end
end SharpPeriods.SpecializationExact
