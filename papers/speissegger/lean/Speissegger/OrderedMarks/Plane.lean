module

public import Speissegger.OrderedMarks.Definable
public import Speissegger.COne.Split
public import Speissegger.COne.Conclusions

@[expose] public section

/-! # Joint definability of ordered marks on planar first returns -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin

namespace Speissegger.OrderedMarks

set_option autoImplicit false

variable {A : Type} {V : A × Plane → Plane} {D W H : Set (A × Plane)}

def returns (V : A × Plane → Plane) (W H : Set (A × Plane)) (m : ℕ) : Set (Data A Plane m) :=
  {z | (z.1.1,z.1.2.1) ∈ W ∧ (z.1.1,z.1.2.2) ∈ W ∧
    Marked (fun w => V (z.1.1,w)) (sliceAt H z.1.1) z.1.2.1 z.1.2.2 z.2}

theorem domain (m : ℕ) : returns (D.indicator V) W H m = returns V (W ∩ D) (H ∩ D) m := by
  ext ⟨⟨a,x,y⟩,p⟩
  constructor
  · rintro ⟨hx,hy,t,γ,h,rfl,rfl,hp⟩
    obtain ⟨hu,hv,h'⟩ := COne.on_domain.mp h
    exact ⟨⟨hx,hu⟩,⟨hy,hv⟩,t,γ,h',rfl,rfl,hp⟩
  rintro ⟨⟨hx,hu⟩,⟨hy,hv⟩,t,γ,h,rfl,rfl,hp⟩
  exact ⟨hx,hy,t,γ,COne.on_domain.mpr ⟨hu,hv,h⟩,rfl,rfl,hp⟩

variable [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]

theorem global_plane (hm : Recovery.MonotoneFamily sourceAtoms V)
    (ha : ∀ a, COne.Regular (fun z => V (a,z))) (hv : DefMap sourceAtoms univ V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a))
    (m : ℕ) : Definable sourceAtoms (returns V W H m) := by
  obtain ⟨k,hk⟩ := COne.global_subsegment_depth source_tests ha hv hw
  have he : returns V W H m =
      {z | (z.1.1,z.1.2.1) ∈ W ∧ (z.1.1,z.1.2.2) ∈ W ∧ z ∈ tests V H k m} := by
    ext ⟨⟨a,x,y⟩,p⟩
    constructor
    · rintro ⟨hx,hy,t,γ,h,rfl,rfl,hp⟩
      have hchain := hk a _ _ γ 0 t 0 t (hc a) (hd a) h hx hy le_rfl le_rfl (hd a) h
      have hs := COne.split_chain (ha a) h (Set.disjoint_right.mp (hd a) hy) hchain
      exact ⟨hx,hy,witnessed h hs hp⟩
    exact fun ⟨hx,hy,h⟩ => ⟨hx,hy,Witness.sound h⟩
  rw [he]
  let p := (DefMap.var (T := sourceAtoms) (X := Data A Plane m)).fst
  exact ((p.fst.pair p.snd.fst).test hw).inter
    (((p.fst.pair p.snd.snd).test hw).inter (definable_tests hm hh k m))

theorem planar (hv : Subanalytic.Global (graphOn D V)) (hr : COne.RegularDomain D V)
    (hw : Definable sourceAtoms W) (hh : Definable sourceAtoms H)
    (hc : ∀ a, IsPreconnected (sliceAt W a)) (hd : ∀ a, Disjoint (sliceAt H a) (sliceAt W a))
    (m : ℕ) : Definable sourceAtoms (returns V (W ∩ D) (H ∩ D) m) := by
  rw [← domain]
  exact global_plane (COne.monotone_family hv hr) hr.extended
    (COne.indicator_definable hv.definable) hw hh hc hd m

end Speissegger.OrderedMarks
