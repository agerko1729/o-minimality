module

public import PeriodConnecting.Scalars
public import PeriodFormalConnection.Difference
public import PeriodBaseChange.Restrictions

@[expose] public section

/-! # Compatible base derivations and naturality on cohomology -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.RelativeBase (Arrow restrict ascend)
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
    {τ : Derivation ℂ K K} {σ : Derivation ℂ L L}
    {m k : ℕ} {A : Covering m K} {B : Covering m L}

def Related (u : K →ₐ[ℂ] L) (τ : Derivation ℂ K K) (σ : Derivation ℂ L L) := ∀ c, σ (u c) = u (τ c)

namespace Vector

variable (F : Vector τ A) (G : Vector σ B) {u : K →ₐ[ℂ] L} (h : Related u τ σ)

def restriction : Vector τ (restrict u B) where
  lift i := {
    rate := (G.lift i).rate
    product := (G.lift i).product
    base c := ((G.lift i).base (u c)).trans (congrArg (algebraMap L (B.ring i)) (h c)) }
  compatible i j p := G.compatible i j p

theorem ascend_total (x : (restrict u B).cochains.Cochain) :
    G.total ((ascend u B).total x) = (ascend u B).total ((G.restriction h).total x) := by
  funext n i
  exact ((ascend u B).atNode i).complete_map ((G.restriction h).lift i) (G.lift i) (fun _ => rfl)
    ((ascend u B).along i) (x n i)

theorem ascend_induced (x : (restrict u B).cochains.Cohomology k) :
    G.induced k ((ascend u B).induced k x) = (ascend u B).induced k ((G.restriction h).induced k x) := by
  obtain ⟨v,rfl⟩ := (restrict u B).cochains.surj k x
  simp only [Vector.induced_class,Arrow.induced_class]
  exact congrArg _ (Subtype.ext (G.ascend_total h v.1))

include h in
theorem base_change (f : Arrow u A B) (x : A.cochains.Cohomology k) :
    G.induced k (f.induced k x) = f.induced k (F.induced k x) := by
  rw [f.descend,f.descend,G.ascend_induced h,F.natural]

end Vector

theorem ascend_onto (u : K →ₐ[ℂ] L) (B : Covering m L) (n : ℕ) (i : Index m) :
    Function.Surjective ((ascend u B).cell n i) := by
  apply RelativeBase.Lift.surjective ((ascend u B).atNode i) Function.surjective_id _ _ ((ascend u B).along i)
  rfl

theorem ascend_graded (u : K →ₐ[ℂ] L) (B : Covering m L) {x : B.cochains.Cochain}
    (h : x ∈ B.cochains.grade k) :
    ∃ y ∈ (restrict u B).cochains.grade k, (ascend u B).total y = x := by
  choose z hz using fun n i => ascend_onto u B n i (x n i)
  let y : (restrict u B).cochains.Cochain := fun n i => if n+(shape m).level i = k then z n i else 0
  refine ⟨y,fun _ _ h' => ite_eq_right h',?_⟩
  funext n i
  rw [Arrow.component]
  dsimp only [y]
  split
  · exact hz _ _
  rename_i he
  rw [map_zero,h n i he]

end SharpPeriods.FormalConnection


end

/-! # Absolute forms, their projection and the connecting homotopy -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.RelativeBase (Arrow restrict ascend)
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K] {τ : Derivation ℂ K K}
    {m k : ℕ} (A : Covering m K)

def stationary : Vector 0 A where
  lift _ := {rate := 0,product := fun _ _ => by simp,base := fun _ => by simp}
  compatible _ _ _ _ := (map_zero _).symm

theorem stationary_total (x : A.cochains.Cochain) : (stationary A).total x = 0 := by
  funext n i
  let F := (stationary A).lift i
  have he := Lift.complete_smul F F 0 (fun a => (mul_zero _).symm) (x n i)
  rw [zero_smul] at he
  exact he

abbrev ground (K : Type) [CommRing K] [Algebra ℂ K] : ℂ →ₐ[ℂ] K := Algebra.ofId ℂ K

abbrev absolute := restrict (ground K) A

abbrev quotient := ascend (ground K) A

theorem over_ground : Related (ground K) 0 τ := by
  intro c
  change τ (algebraMap ℂ K c) = algebraMap ℂ K 0
  rw [Derivation.map_algebraMap,map_zero]

namespace Vector

variable {A} (F : Vector τ A)

def asAbsolute : Vector 0 (absolute A) := F.restriction over_ground

def tangent : Difference 0 (absolute A) (absolute A) :=
  ⟨stationary (absolute A),F.asAbsolute,Hom.id _⟩

/-- Contract an absolute form and project to a relative form.
The column sign is included. -/
def contract : (absolute A).cochains.Cochain →+ A.cochains.Cochain :=
  (quotient A).total.toAddMonoidHom.comp F.tangent.total.toAddMonoidHom

theorem contraction {u : (absolute A).cochains.Cochain} (h : u ∈ (absolute A).cochains.grade (k+1)) :
    F.contract u ∈ A.cochains.grade k := (quotient A).graded k (F.tangent.graded h)

theorem contraction_zero {u : (absolute A).cochains.Cochain} (h : u ∈ (absolute A).cochains.grade 0) :
    F.contract u = 0 := by
  change (quotient A).total (F.tangent.total u) = 0
  rw [Difference.degree_zero _ h,map_zero]

theorem cartan (u : (absolute A).cochains.Cochain) :
    F.total ((quotient A).total u) = A.cochains.D (F.contract u) + F.contract ((absolute A).cochains.D u) := by
  have he := F.tangent.homotopy u
  change F.asAbsolute.total ((Hom.id _).total u) - (Hom.id _).total ((stationary (absolute A)).total u) = _ at he
  rw [Hom.total_id,stationary_total,map_zero,sub_zero] at he
  rw [ascend_total F (over_ground (τ:=τ))]
  change (quotient A).total (F.asAbsolute.total u) = _
  rw [he,map_add,Arrow.differential]
  rfl

end Vector
end SharpPeriods.FormalConnection


end

/-! # Absolute lifts compute the value of the connection -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.RelativeBase (Arrow restrict ascend)
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K] {τ : Derivation ℂ K K}
    {m k : ℕ} {A : Covering m K}

theorem lifts (z : A.cochains.Cohomology k) :
    ∃ x : A.cochains.cycles k, A.cochains.classOf k x = z ∧
      ∃ u ∈ (absolute A).cochains.grade k, (quotient A).total u = x.val := by
  obtain ⟨x,rfl⟩ := A.cochains.surj k z
  exact ⟨x,rfl,ascend_graded (ground K) A x.2.1⟩

namespace Vector

variable (F : Vector τ A) {x : A.cochains.cycles k} {u : (absolute A).cochains.Cochain}
    (hg : u ∈ (absolute A).cochains.grade k) (he : (quotient A).total u = x.val)

include hg in
theorem correction : A.cochains.D (F.contract u) ∈ A.cochains.boundaries k := by
  cases k with
  | zero => rw [F.contraction_zero hg,map_zero];exact Submodule.zero_mem _
  | succ k => exact ⟨_,F.contraction hg,rfl⟩

include he in
theorem connecting_formula : F.contract ((absolute A).cochains.D u) = F.total x.1 - A.cochains.D (F.contract u) := by
  rw [← he,cartan,add_sub_cancel_left]

include hg he in
theorem connecting_cycle : F.contract ((absolute A).cochains.D u) ∈ A.cochains.cycles k := by
  rw [F.connecting_formula he]
  exact (A.cochains.cycles k).sub_mem (F.cycle x.2) (A.cochains.complex A.cancel k (F.correction hg))

include he in
theorem in_kernel : (quotient A).total ((absolute A).cochains.D u) = 0 := by
  rw [Arrow.differential,he]
  exact x.2.2

/-- Differentiate any absolute lift and contract the result along
the base vector field. The answer is the same class for every
choice of lift, including in degree zero. -/
theorem connecting : F.induced k (A.cochains.classOf k x) =
    A.cochains.classOf k ⟨F.contract ((absolute A).cochains.D u),F.connecting_cycle hg he⟩ := by
  rw [induced_class,A.cochains.same]
  change F.total x.1-F.contract ((absolute A).cochains.D u) ∈ _
  rw [F.connecting_formula he,sub_sub_cancel]
  exact F.correction hg

end Vector
end SharpPeriods.FormalConnection
