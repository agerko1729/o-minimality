module

public import PeriodRelativeBettiCone.Relative

@[expose] public section

/-!
# Presenting a relative singular homology group by generators and boundaries
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Topology Cycles.Chains

variable {M V : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
  {X Y : TopCat.{0}} (A : Set X) (k : ℕ) (L : M →ₗ[ℂ] Chain X k) (Z B : Submodule ℂ M)

/-- The comparison is specified already on chain representatives. -/
structure Computes : Prop where
  cycle : ∀ {x}, x ∈ Z → IsCycle A k (L x)
  boundary : ∀ {x}, x ∈ B → residue A k (L x) = 0
  kernel : ∀ {x}, x ∈ Z → residue A k (L x) = 0 → x ∈ B
  onto : ∀ v : H A k, ∃ x ∈ Z, Represents A k (L x) v

def evaluateCone (f : C(Y,X)) : (send f).cone.V →ₗ[ℂ] Chain X k :=
  (LinearMap.proj k).comp (LinearMap.fst ℂ (Chains X) (Chains Y))

theorem computes_cone (f : C(Y,X)) (hf : IsEmbedding f) :
    Computes (range f) k (evaluateCone k f) ((send f).cone.cycles k) ((send f).cone.bounds k) where
  cycle := cycle_sound f
  boundary := boundary_sound f
  kernel := cone_kernel f hf
  onto v := by
    obtain ⟨c,hc⟩ := representative _ _ v
    obtain ⟨x,hx,he⟩ := cone_lift f hf c hc.isCycle
    exact ⟨x,hx,by change Represents _ _ (x.1 k) _; rwa [he]⟩

namespace Computes

variable {A k L Z B} (h : Computes A k L Z B)

include h in
theorem maps : Z ≤ Cycles.Chains.cycles A k L := by
  intro z hz
  obtain ⟨v,hv⟩ := (h.cycle hz).represents
  exact ⟨v,hv.symm⟩

def read : Z →ₗ[ℂ] H A k := (classOf A k L).comp (Submodule.inclusion h.maps)

theorem represents (z : Z) : Represents A k (L z.val) (h.read z) :=
  represents_class _ _ _ (Submodule.inclusion h.maps z)

theorem surjective : Function.Surjective h.read := by
  intro v
  obtain ⟨x,hx,he⟩ := h.onto v
  exact ⟨⟨x,hx⟩,image_injective A k ((h.represents _).symm.trans he)⟩

theorem ker : h.read.ker = B.comap Z.subtype := by
  ext z
  change h.read z = 0 ↔ z.val ∈ B
  rw [← (image_injective A k).eq_iff,map_zero,← show residue A k _ = _ from h.represents z]
  exact ⟨h.kernel z.2,h.boundary⟩

def equiv : (Z ⧸ B.comap Z.subtype) ≃ₗ[ℂ] H A k :=
  (Submodule.quotEquivOfEq _ _ h.ker.symm).trans (h.read.quotKerEquivOfSurjective h.surjective)

include h in
theorem pull {P Q : Submodule ℂ V} (s : V →ₗ[ℂ] M) (p : ∀ x ∈ P, s x ∈ Z) (q : ∀ x ∈ Q, s x ∈ B)
    (inj : ∀ x ∈ P, s x ∈ B → x ∈ Q) (surj : ∀ z ∈ Z, ∃ x ∈ P, z - s x ∈ B) :
    Computes A k (L.comp s) P Q where
  cycle hx := h.cycle (p _ hx)
  boundary hx := h.boundary (q _ hx)
  kernel hx he := inj _ hx (h.kernel (p _ hx) he)
  onto v := by
    obtain ⟨z,hz,he⟩ := h.onto v
    obtain ⟨x,hx,hb⟩ := surj _ hz
    have hd := h.boundary hb
    rw [map_sub,map_sub,sub_eq_zero] at hd
    exact ⟨x,hx,hd.symm.trans he⟩

theorem quasi {C D : Complex} {P : D.V →ₗ[ℂ] Chain X k}
    (u : Computes A k P (D.cycles k) (D.bounds k)) (f : Map C D) (hf : f.QuasiAt k) :
    Computes A k (P.comp f.toLinear) (C.cycles k) (C.bounds k) :=
  u.pull _ (fun _ => f.cycle) (fun _ => f.bound) (fun _ => hf.inj) (fun _ => hf.surj)

end Computes

end SharpPeriods.Hyperdescent
