module

public import PeriodBoundaryDensity.Fibers
public import PeriodBoundaryPull.Theorem

@[expose] public section

/-!
# Unipotent algebraic arcs detect all meromorphic C1 tests
-/

namespace SharpPeriods.BoundaryDensity

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice BoundarySpaces

set_option autoImplicit false

noncomputable section

/-!
## Testing freeness of double grades by arcs
-/

section d7strict

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
open BoundaryFlag (rows act Flags)
open BoundaryRegular (Converges)
variable {R : Type} [CommRing R]
open BoundaryPull (Strict Covered)
variable {f : R →+* K} {g : ℕ→(R →+* K)}
theorem Approximates.intersection (h : Approximates f g) (P Q : Modules R r) :
    ∀ᶠk in atTop,Module.finrank K ↥(fiber (g k) P ⊓ fiber (g k) Q)=Module.finrank K ↥(fiber f P ⊓ fiber f Q) := by
  filter_upwards [h.rank P,h.rank Q,h.rank (P⊔Q)] with k hp hq hi
  rw [add_fiber,add_fiber] at hi
  have a := (fiber (g k) P).finrank_sup_add_finrank_inf_eq (fiber (g k) Q)
  rw [hp,hq,hi] at a
  exact Nat.add_left_cancel (a.trans ((fiber f P).finrank_sup_add_finrank_inf_eq (fiber f Q)).symm)

theorem acted (u : Row K r ≃ₗ[K] Row K r) (P Q : Sub K r) :
    Module.finrank K ↥(act u P⊓act u Q)=Module.finrank K ↥(P⊓Q) := by
  rw [act,act,←Submodule.map_inf _ u.injective,LinearEquiv.finrank_map_eq]

variable (F : ℤ→Modules R r) (W : Fin (l+1)→Modules R r)
def Flagged (f : R →+* K) := Flags (fiber f ∘ F) (fiber f ∘ W)

theorem strictly {U : Sq K r} (hu : IsUnit U) (h : Flagged F W f) :
    Strict (domain U) (fiber f ∘ F) (fiber f ∘ W) ↔
      ∀i p,Module.finrank ℂ ↥(place.limit (act (right U hu) (fiber f (F p))) ⊓
          place.limit (act (right U hu) (fiber f (W i)))) = Module.finrank K ↥(fiber f (F p)⊓fiber f (W i)) := by
  rw [BoundaryPull.strict_iff hu h]
  have ht := BoundaryPull.flags (right U hu) h
  rw [place.criterion _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.2.2]
  simp only [Function.comp_apply,acted]

theorem Approximates.strict (h : Approximates f g) {U : Sq K r} (hu : IsUnit U) (hf : Flagged F W f)
    (he : ∀ᶠk in atTop,Flagged F W (g k) ∧ Strict (domain U) (fiber (g k) ∘ F) (fiber (g k) ∘ W)) :
    Strict (domain U) (fiber f ∘ F) (fiber f ∘ W) := by
  refine (strictly F W hu hf).mpr fun i p=>?_
  obtain ⟨k,⟨ha,hb⟩,hc,hd,he⟩ := (he.and ((h.central (F p) hu).and
    ((h.central (W i) hu).and (h.intersection (F p) (W i))))).exists
  rw [←hc,←hd,←he]
  exact (strictly F W hu ha).mp hb i p

variable [Algebra ℂ R] [Algebra.FiniteType ℂ R] (a : R →ₐ[ℂ] K)
theorem approximate :
    ∃ (c : ℕ→ℝ) (γ : ∀j,Arc R (c j)),Approximates a.toRingHom (fun j=>(γ j).germ.toRingHom) := by
  obtain ⟨c,γ,hg,hz⟩ := BoundaryRegular.approximation a
  refine ⟨c,γ,hg,fun k x hx=>?_⟩
  exact (((γ k).germ_rep x).congr (.of_forall fun z=>hz k z x hx)).unique Rep.zero

variable (u : Fin n→R) (Y : Fin n→Sq R r)
def NormalTest (S : Set ℚ) (a : R →ₐ[ℂ] K) :=
  ∀P,Normal (connection (BoundaryLattice.pull u Y a)) S P → Strict P (fiber a.toRingHom ∘ F) (fiber a.toRingHom ∘ W)

theorem normalized {S : Set ℚ} (hs : Separate S) (ha : Flagged F W a.toRingHom)
    (test : ∀(c:ℝ) (γ:Arc R c), Flagged F W γ.germ.toRingHom ∧ NormalTest F W u Y S γ.germ) :
    NormalTest F W u Y S a := by
  intro P hp
  obtain ⟨_,γ,h⟩ := approximate a
  obtain ⟨U,_,hu,_,_,rfl⟩ := BoundaryPull.normal_frame hs hp
  apply h.strict F W hu ha
  filter_upwards [Converges.normal (Converges.pull u Y h.approaches) hp] with k hk
  exact ⟨(test _ (γ k)).1,(test _ (γ k)).2 _ hk.1⟩

end d7strict

/-!
## Unipotent algebraic arcs detect all meromorphic C1 tests
-/

section d7unip

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r l : ℕ}
variable {s m n : ℕ}
open BoundaryFlag (rows act Flags)
open BoundaryRegular (Converges)
variable {R : Type} [CommRing R]
variable [Algebra ℂ R] (F : ℤ→Modules R r) (W : Fin (l+1)→Modules R r)
  (u : Fin n→R) (Y : Fin n→Sq R r)

def Test := ∀ (c : ℝ) (γ : Arc R c), NormalTest F W u Y {0} γ.germ
def Covered (a : R →ₐ[ℂ] K) :=
  BoundaryPull.Covered (BoundaryLattice.pull u Y a) (fiber a.toRingHom ∘ F) (fiber a.toRingHom ∘ W)

theorem pulled (a : R →ₐ[ℂ] K) (p : BoundaryPull.Change) :
    fiber (r:=r) (p.field.comp a).toRingHom = p.space ∘ fiber a.toRingHom :=
  funext fun L=>change a.toRingHom p L

variable [Algebra.FiniteType ℂ R] (ht : CurveTest.Test u Y) (h : ∀a:R →ₐ[ℂ] K,Flagged F W a.toRingHom)
include ht h in
theorem detection : Test F W u Y ↔ ∀a,Covered F W u Y a := by
  constructor
  · intro hb a
    obtain ⟨k,hk,P,hp⟩ := BoundaryPull.accessible (BoundaryRegular.affine a ht)
    let p := BoundaryPull.power k hk
    let g := p.field.comp a
    have hc := normalized F W g u Y zero_separate (h g) (fun c γ=>⟨h γ.germ,hb c γ⟩)
    have ha : Normal (connection (BoundaryLattice.pull u Y g)) {0} P := by
      rw [show g=p.field.comp a from rfl,p.pulls]
      exact hp
    have hv := hc P ha
    rw [show g=p.field.comp a from rfl,pulled] at hv
    exact ⟨k,hk,P,hp,hv⟩
  intro hb c γ P hp
  exact (BoundaryPull.already (h _) hp).mp (hb _)

include ht h in
theorem changed (a : R →ₐ[ℂ] K) (p : BoundaryPull.Change) :
    Covered F W u Y a ↔ Covered F W u Y (p.field.comp a) := by
  rw [Covered,Covered,p.pulls,pulled]
  exact BoundaryPull.invariant (BoundaryPull.accessible (BoundaryRegular.affine a ht)) (h a) p

def Claims : Prop :=
  (∀ (R : Type) [CommRing R] (r : ℕ) (f : R →+* K) (g : ℕ→(R →+* K)),Approximates f g →
    ∀(P Q : Modules R r) (U:Sq K r) (hu:IsUnit U),∀ᶠk in atTop,
    place.limit (act (right U hu) (fiber (g k) P))=place.limit (act (right U hu) (fiber f P)) ∧
    Module.finrank K ↥(fiber (g k) P ⊓ fiber (g k) Q)=Module.finrank K ↥(fiber f P ⊓ fiber f Q)) ∧
  ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] (r n l:ℕ)
    (F:ℤ→Modules R r) (W:Fin (l+1)→Modules R r) (u:Fin n→R) (Y:Fin n→Sq R r),
    CurveTest.Test u Y → (∀a:R →ₐ[ℂ] K,Flagged F W a.toRingHom) →
    (Test F W u Y ↔ ∀a,Covered F W u Y a) ∧
    (∀ (a : R →ₐ[ℂ] K) (p : BoundaryPull.Change),Covered F W u Y a ↔ Covered F W u Y (p.field.comp a)) ∧
    ∀(S : Set ℚ),Separate S → ((∀c (γ:Arc R c),NormalTest F W u Y S γ.germ) ↔ ∀a,NormalTest F W u Y S a)

theorem verified : Claims := by
  refine ⟨fun _ _ _ _ _ h P Q _ hu=>(h.central P hu).and (h.intersection P Q),?_⟩
  intro R _ _ _ r n l F W u Y ht h
  exact ⟨detection F W u Y ht h,changed F W u Y ht h,fun S hs=>
    ⟨fun he a=>normalized F W a u Y hs (h _) (fun c γ=>⟨h _,he c γ⟩),fun he _ γ=>he γ.germ⟩⟩

end d7unip

end
end SharpPeriods.BoundaryDensity
