module

public import PeriodGeometricIntegrals.Comparison

@[expose] public section

/-!
# Reindexing diagram cycles under equal paths with equal endpoints
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open SharpLN.LN SharpLN.Filtration Stokes.Description Volumes GeometricScalar Boxes
variable {b a : ℕ} (Q : Hartshorne.Presentation a)

abbrev slotH (x : RealSpace a) := (Q.bundle.fiber x).H Q.degree

variable {x y s t : RealSpace a}

def reindex (e : x = s) (u : slotH Q x) : slotH Q s := e ▸ u

theorem reindex_value (e : x = s) (u : slotH Q x) :
    Q.pairing.value s (reindex Q e u) = Q.pairing.value x u := by subst s; rfl

theorem reindex_path (γ : Path x y) (δ : Path s t) (e : x = s) (h : y = t)
    (he : ∀ z, γ z = δ z) (u : slotH Q x) (v : slotH Q y)
    (hu : Q.bundle.Travels γ Q.degree u v) :
    Q.bundle.Travels δ Q.degree (reindex Q e u) (reindex Q h v) := by
  subst s
  subst t
  have eq : γ = δ := Path.ext (funext he)
  subst δ
  exact hu

variable {U : Set (RealSpace (b+a))} {p q : RealSpace (b+a)}
  (γ : Path p q) (hp : p ∈ U) (hq : q ∈ U) (hu : ∀ t,γ t ∈ U)

def restrictedPath : Path (⟨p,hp⟩ : U) ⟨q,hq⟩ :=
  ⟨⟨fun t => ⟨γ t,hu t⟩,γ.continuous.subtype_mk _⟩,Subtype.ext γ.source,Subtype.ext γ.target⟩

end SharpPeriods.GeometricIntegrals
