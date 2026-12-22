module

public import Speissegger.Recovery.SphereSystem
public import Speissegger.Recovery.GlobalWitness

@[expose] public section

/-!
# Finite spherical certificates with a variable stereographic pole

The pole need not be chosen definably. The tests below register
all sound witnesses, even those using a chart in which the given
section loses connectedness.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin
open Speissegger.Recovery

namespace Speissegger.Sphere

set_option autoImplicit false

variable {A : Type} {B : Set A} {V : A × Space → Space} {H W : Set (A × Space)}

def painted (H : Set (A × Space)) : Set ((A × Space) × Plane) :=
  {w | (w.1.1,paint w.1.2 w.2) ∈ H}

def register (w : ((A × Space) × Ends) × Plane) : (A × Pair) × Space :=
  ((w.1.1.1,paint w.1.1.2 w.1.2.1,paint w.1.1.2 w.1.2.2),paint w.1.1.2 w.2)

def evidence (B : Set A) (V : A × Space → Space) (W H : Set (A × Space)) (k : ℕ) :
    Set (((A × Space) × Ends) × Plane) :=
  {w | w.1.1 ∈ B ×ˢ globe ∧ (w.1.1,w.1.2.1) ∈ painted W ∧ (w.1.1,w.1.2.2) ∈ painted W ∧
    w ∈ witnessed (projected B V) (painted H) k}

def CanSee (X : Space → Space) (W H : Set Space) : Prop :=
  ∀ γ t, Segment X H γ 0 t → γ 0 ∈ W → γ t ∈ W →
    ∃ n ∈ globe, pole n ∉ γ '' Icc 0 t ∧ IsPreconnected (paint n ⁻¹' W)

theorem Exposed.canSee {X : Space → Space} {W H : Set Space} (h : Exposed X W H)
    (hw : W ⊆ globe) (hc : IsPreconnected W) : CanSee X W H := by
  intro γ t hγ h₀ h₁
  obtain ⟨p,hp,hw',hγ'⟩ := h γ t hγ h₀ h₁
  obtain ⟨n,hn,rfl⟩ := exists_frame hp
  refine ⟨n,hn,hγ',preconnected_visible hn hc ?_⟩
  exact fun z hz => ⟨hw hz,fun he => hw' ((show z = pole n from he) ▸ hz)⟩

theorem evidence_sound (ht : ∀ a ∈ B, Tangent (fun z => V (a,z))) (k : ℕ) :
    register '' evidence B V W H k ⊆ markedReturns V W H := by
  rintro _ ⟨⟨⟨⟨m,n⟩,x,y⟩,z⟩,⟨⟨hm,hn⟩,hx,hy,h⟩,rfl⟩
  have hmark := witnessed_sound h
  change Returns.Marked (fun w => projected B V ((m,n),w)) (paint n ⁻¹' sliceAt H m) x y z at hmark
  rw [projected_eq hm hn] at hmark
  obtain ⟨t,γ,hseg,h₀,h₁,s,hs,he⟩ := hmark
  exact ⟨hx,hy,t,fun u => paint n (γ u),paint_segment hn (ht _ hm) hseg,
    congrArg (paint n) h₀,congrArg (paint n) h₁,s,hs,congrArg (paint n) he⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A] {L : Set Atom}

theorem painted_definable (hh : Definable L H) : Definable L (painted H) := by
  let p := DefMap.var (T := L) (X := (A × Space) × Plane)
  exact (p.fst.fst.pair (paint_definable p.fst.snd p.snd)).test hh

theorem register_definable : DefMap L univ (register (A := A)) := by
  let p := DefMap.var (T := L) (X := ((A × Space) × Ends) × Plane)
  let n := p.fst.fst.snd
  exact (p.fst.fst.fst.pair ((paint_definable n p.fst.snd.fst).pair
    (paint_definable n p.fst.snd.snd))).pair (paint_definable n p.snd)

theorem evidence_definable (hc : CompactCoverage (B ×ˢ globe)) (hB : IsCompact B)
    (hb : Definable sourceAtoms B) (ha : AnalyticOnNhd ℝ V (B ×ˢ globe))
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H) (k : ℕ) :
    Definable sourceAtoms (evidence B V W H k) := by
  let p := DefMap.var (T := sourceAtoms) (X := ((A × Space) × Ends) × Plane)
  let x := p.fst.fst
  have hw' := painted_definable hw
  have he := witnessed_definable (projected_passage hc hB hb ha) (painted_definable hh) k
  exact (x.test (surface_definable hb)).inter
    (((x.pair p.fst.snd.fst).test hw').inter (((x.pair p.fst.snd.snd).test hw').inter he))

theorem evidence_complete (hB : IsCompact B) (hb : Definable sourceAtoms B)
    (ha : AnalyticOnNhd ℝ V (B ×ˢ globe)) (ht : ∀ a ∈ B, Tangent (fun z => V (a,z)))
    (hw : Definable sourceAtoms W) (hsw : W ⊆ B ×ˢ globe)
    (hd : ∀ a ∈ B, Disjoint (sliceAt H a) (sliceAt W a))
    (he : ∀ a ∈ B, CanSee (fun z => V (a,z)) (sliceAt W a) (sliceAt H a)) :
    ∃ k, markedReturns V W H = register '' evidence B V W H k := by
  obtain ⟨k,hk⟩ := witnessed_complete planar_bound (projected_definable hB hb ha)
    (projected_analytic ha) (painted_definable hw)
  refine ⟨k,Subset.antisymm ?_ (evidence_sound ht k)⟩
  rintro ⟨⟨m,x,y⟩,z⟩ ⟨hx,hy,t,γ,hγ,rfl,rfl,s,hs,rfl⟩
  have hm : m ∈ B := (hsw hx).1
  obtain ⟨n,hn,hmiss,hconn⟩ := he m hm γ t hγ hx hy
  let f := fun t => read n (γ t)
  have heq (u) (hu : u ∈ Icc 0 t) : paint n (f u) = γ u :=
    paint_read hn ⟨hγ.surface hu,fun heq => hmiss ⟨u,hu,heq⟩⟩
  have h₀ := heq _ (left_mem_Icc.mpr hγ.lt.le)
  have h₁ := heq _ (right_mem_Icc.mpr hγ.lt.le)
  have hx' : ((m,n),f 0) ∈ painted W := by change (m,paint n (f 0)) ∈ W; rwa [h₀]
  have hy' : ((m,n),f t) ∈ painted W := by change (m,paint n (f t)) ∈ W; rwa [h₁]
  have hmark : Returns.Marked (fun w => projected B V ((m,n),w)) (sliceAt (painted H) (m,n))
      (f 0) (f t) (f s) := by
    rw [projected_eq hm hn]
    exact ⟨t,f,read_segment hn (ht _ hm) hγ hmiss,rfl,rfl,s,hs,rfl⟩
  have hcert := hk (painted H) (m,n) _ _ _ hconn ((hd m hm).preimage (paint n)) hx' hy' hmark
  exact ⟨(((m,n),f 0,f t),f s),⟨⟨hm,hn⟩,hx',hy',hcert⟩,by simp only [register,h₀,h₁,heq _ hs]⟩

end Speissegger.Sphere
