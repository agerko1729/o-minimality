module

public import Speissegger.Recovery.SpherePath
public import Speissegger.Recovery.SphereWitness

@[expose] public section

/-! # Definability of a single-chart spherical certificate -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge
open DulacOmin Speissegger.Recovery

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {H : Set (A × Space)} {B : Set A}

def record (w : (A × Space) × Ends) : A × Pair := (w.1.1,paint w.1.2 w.2.1,paint w.1.2 w.2.2)
def reports (B : Set A) (V : A × Space → Space) (H : Set (A × Space)) (k : ℕ) : Set (A × Pair) :=
  {w | w.1 ∈ B ∧ Report (fun p => V (w.1,p)) (sliceAt H w.1) k w.2.1 w.2.2}

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {L : Set Atom}

theorem space_eq {f g : A → Space} (hf : DefMap L univ f) (hg : DefMap L univ g) :
    Definable L {w | f w = g w} := by
  simpa only [mem_singleton_iff,sub_eq_zero] using (hf.sub hg).test Definable.origin

theorem record_definable : DefMap L univ (record (A := A)) := by
  let p := DefMap.var (T := L) (X := (A × Space) × Ends)
  exact p.fst.fst.pair ((paint_definable p.fst.snd p.snd.fst).pair
    (paint_definable p.fst.snd p.snd.snd))

theorem reports_definable (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (hh : Definable sourceAtoms H) (k : ℕ) : Definable sourceAtoms (reports B V H k) := by
  let C := {w : (A × Space) × Ends | w.1 ∈ B ×ˢ globe} ∩ Returns.chains (projected B V) (painted H) k
  have hC : Definable sourceAtoms C :=
    (DefMap.var.fst.test (surface_definable hb)).inter
      (global_chains (projected_passage hc hB hb ha) (painted_definable hh) k)
  have he : reports B V H k = record '' C := by
    ext ⟨m,x,y⟩
    constructor
    · rintro ⟨hm,n,hn,u,v,hx,hy,h⟩
      refine ⟨((m,n),u,v),⟨⟨hm,hn⟩,?_⟩,Prod.ext rfl (Prod.ext hx hy)⟩
      change Returns.Chain (fun z => projected B V ((m,n),z)) _ k u v
      rw [projected_eq hm hn]
      exact h
    rintro ⟨⟨⟨b,n⟩,u,v⟩,⟨⟨hm,hn⟩,h⟩,heq⟩
    rw [← heq]
    change Returns.Chain (fun z => projected B V ((b,n),z)) _ k u v at h
    rw [projected_eq hm hn] at h
    exact ⟨hm,n,hn,u,v,rfl,rfl,h⟩
  rw [he]
  exact (record_definable.restrict hC (subset_univ _)).image

end Speissegger.Sphere.Itinerary
