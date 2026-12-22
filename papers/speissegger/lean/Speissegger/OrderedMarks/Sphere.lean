module

public import Speissegger.OrderedMarks.Definable
public import Speissegger.COne.SphereSplit
public import Speissegger.COne.Conclusions

@[expose] public section

/-! # Ordered marks on first returns through open subsets of the sphere -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin Speissegger.Sphere

namespace Speissegger.OrderedMarks.Spherical

set_option autoImplicit false

variable {A : Type} {V : A × Space → Space} {D W H : Set (A × Space)} {m : ℕ}

def Marked (X : Space → Space) (H : Set Space) (x y : Space) (p : Fin m → Space) : Prop :=
  ∃ t γ, Segment X H γ 0 t ∧ γ 0 = x ∧ γ t = y ∧ Records γ 0 t p

def returns (V : A × Space → Space) (W H : Set (A × Space)) (m : ℕ) : Set (Data A Space m) :=
  {z | (z.1.1,z.1.2.1) ∈ W ∧ (z.1.1,z.1.2.2) ∈ W ∧
    Marked (fun w => V (z.1.1,w)) (sliceAt H z.1.1) z.1.2.1 z.1.2.2 z.2}

theorem domain (m : ℕ) : returns (D.indicator V) W H m = returns V (W ∩ D) (H ∩ D) m := by
  ext ⟨⟨a,x,y⟩,p⟩
  constructor
  · rintro ⟨hx,hy,t,γ,h,rfl,rfl,hp⟩
    obtain ⟨hu,hv,h'⟩ := COne.Spherical.on_domain.mp h
    exact ⟨⟨hx,hu⟩,⟨hy,hv⟩,t,γ,h',rfl,rfl,hp⟩
  rintro ⟨⟨hx,hu⟩,⟨hy,hv⟩,t,γ,h,rfl,rfl,hp⟩
  exact ⟨hx,hy,t,γ,COne.Spherical.on_domain.mpr ⟨hu,hv,h⟩,rfl,rfl,hp⟩

def evidence (V : A × Space → Space) (H : Set (A × Space)) (k m : ℕ) :
    Set (Data A Space m × Data Space Plane m) :=
  {w | let n := w.2.1.1
       n ∈ globe ∧ paint n w.2.1.2.1 = w.1.1.2.1 ∧ paint n w.2.1.2.2 = w.1.1.2.2 ∧
       (∀ i, paint n (w.2.2 i) = w.1.2 i) ∧
       (((w.1.1.1,n),w.2.1.2),w.2.2) ∈ tests (projected univ V) (painted H) k m}

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem definable_evidence (hV : COne.Spherical.ProjectedData V) (hh : Definable sourceAtoms H)
    (k m : ℕ) : Definable sourceAtoms (evidence V H k m) := by
  let d := DefMap.var (T := sourceAtoms) (X := Data A Space m × Data Space Plane m)
  let p := d.fst
  let q := d.snd
  let n := q.fst.fst
  have hx := equal_values (paint_definable n q.fst.snd.fst) p.fst.snd.fst
  have hy := equal_values (paint_definable n q.fst.snd.snd) p.fst.snd.snd
  have hmarks := all_marks fun i => equal_values (paint_definable n (read_value q.snd i)) (read_value p.snd i)
  have hw := (((p.fst.fst.pair n).pair q.fst.snd).pair q.snd).test
    (definable_tests hV.monotone (painted_definable hh) k m)
  exact (n.test globe_definable).inter (hx.inter (hy.inter (hmarks.inter hw)))

theorem global_sphere (hv : COne.Spherical.ProjectedData V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a))
    (m : ℕ) : Definable sourceAtoms (returns V W H m) := by
  obtain ⟨k,hk⟩ := hv.split_return hw
  have he : returns V W H m =
      {z | (z.1.1,z.1.2.1) ∈ W ∧ (z.1.1,z.1.2.2) ∈ W ∧ ∃ u, (z,u) ∈ evidence V H k m} := by
    ext ⟨⟨a,x,y⟩,p⟩
    constructor
    · rintro ⟨hx,hy,t,γ,h,rfl,rfl,f,hf,hp⟩
      obtain ⟨n,hn,hmiss,hsp⟩ := hk a _ γ 0 t (hc a) (fun _ hz => hs _ hz) (hd a) h hx hy
      let η := read n ∘ γ
      have heq (s) (hs : s ∈ Icc 0 t) : paint n (η s) = γ s :=
        paint_read hn ⟨h.surface hs,fun he => hmiss ⟨s,hs,he⟩⟩
      refine ⟨hx,hy,((n,η 0,η t),η ∘ f),hn,heq _ (left_mem_Icc.mpr h.lt.le),
        heq _ (right_mem_Icc.mpr h.lt.le),fun i => (heq _ (hp i).1).trans (hp i).2,?_⟩
      change Witness (fun z => projected univ V ((a,n),z)) (paint n ⁻¹' sliceAt H a) k m _ _ _
      rw [projected_eq (mem_univ a) hn]
      exact witnessed (read_segment hn (hv.tangent a) h hmiss) hsp
        ⟨f,hf,fun i => ⟨(hp i).1,rfl⟩⟩
    rintro ⟨hx,hy,⟨⟨n,u,v⟩,q⟩,hn,h₀,h₁,hp,hw⟩
    change Witness (fun z => projected univ V ((a,n),z)) (paint n ⁻¹' sliceAt H a) k m u v q at hw
    rw [projected_eq (mem_univ a) hn] at hw
    obtain ⟨t,γ,h,hu,hv',f,hf,hq⟩ := hw.sound
    exact ⟨hx,hy,t,paint n ∘ γ,paint_segment hn (hv.tangent a) h,
      (congrArg (paint n) hu).trans h₀,(congrArg (paint n) hv').trans h₁,
      f,hf,fun i => ⟨(hq i).1,(congrArg (paint n) (hq i).2).trans (hp i)⟩⟩
  rw [he]
  let p := (DefMap.var (T := sourceAtoms) (X := Data A Space m)).fst
  exact ((p.fst.pair p.snd.fst).test hw).inter
    (((p.fst.pair p.snd.snd).test hw).inter (definable_evidence hv hh k m).ex)

theorem spherical (hv : Subanalytic.Global (graphOn D V)) (hr : COne.Spherical.RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hs : ∀ w ∈ W, w.2 ∈ globe) (hc : ∀ a, IsPreconnected (sliceAt W a))
    (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a))
    (m : ℕ) : Definable sourceAtoms (returns V (W ∩ D) (H ∩ D) m) := by
  rw [← domain]
  exact global_sphere (COne.Spherical.projections hv hr) hw hh hs hc hd m

end Speissegger.OrderedMarks.Spherical
