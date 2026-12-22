module

public import Speissegger.Cycles.Detection

@[expose] public section

/-! # Scalar section parameters for each return map -/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
namespace Speissegger.Cycles
open Frechet

set_option autoImplicit false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {B : Set A} {O : Set Plane} {a : A} {x y : Plane}

namespace Sections

variable (K : Sections V B O) (i : Fin K.count)

def scalar := (fun w : A × Ends => (w.1,w.2.1.1,w.2.2.1)) '' K.graph i

theorem named_scalar (h : Access V B O) : Definable sourceAtoms (K.scalar i) := by
  let w := DefMap.var (T := sourceAtoms) (X := A × Ends)
  exact ((w.fst.pair (w.snd.fst.fst.pair w.snd.snd.fst)).restrict (K.named_graph i h) (subset_univ _)).image

theorem scalar_iff (u v : ℝ) : (a,u,v) ∈ K.scalar i ↔
    ∃ x y, (a,x,y) ∈ K.graph i ∧ x.1 = u ∧ y.1 = v := by
  constructor
  · rintro ⟨⟨b,x,y⟩,h,he⟩
    have ha : b = a := congrArg Prod.fst he
    subst b
    exact ⟨x,y,h,congrArg (fun z => z.2.1) he,congrArg (fun z => z.2.2) he⟩
  rintro ⟨x,y,h,rfl,rfl⟩
  exact ⟨(a,x,y),h,rfl⟩

theorem scalar_graph (hx : (a,x) ∈ K.W i) (hy : (a,y) ∈ K.W i) :
    (a,x.1,y.1) ∈ K.scalar i ↔ (a,x,y) ∈ K.graph i := by
  rw [K.scalar_iff]
  refine ⟨fun ⟨u,v,h,he,hf⟩ => ?_,fun h => ⟨x,y,h,rfl,rfl⟩⟩
  have hi := (K.transverse i a (K.inside i hx).1).project
  have hu : u = x := hi h.1 hx he
  have hv : v = y := hi h.2.1 hy hf
  rwa [hu,hv] at h

theorem scalar_unique (h : Reports K) {u v w : ℝ}
    (hp : (a,u,v) ∈ K.scalar i) (hq : (a,u,w) ∈ K.scalar i) : v = w := by
  obtain ⟨x,y,h₀,hx,hy⟩ := (K.scalar_iff i _ _).mp hp
  obtain ⟨p,q,h₁,hp,hq⟩ := (K.scalar_iff i _ _).mp hq
  have he : x = p := (K.transverse i a (K.inside i h₀.1).1).project h₀.1 h₁.1 (hx.trans hp.symm)
  subst p
  have hh := (h i).2.2.2.1 a x y q h₀ h₁
  exact hy.symm.trans ((congrArg Prod.fst hh).trans hq)

end Sections

def ScalarFunctions (V : A × Plane → Plane) (B : Set A) (O : Set Plane) :=
  ∃ K : Sections V B O, Reports K ∧
    ∀ i, DulacOmin.Named.Names Analytic.realLanguage (K.scalar i) ∧
      (∀ a u v w, (a,u,v) ∈ K.scalar i → (a,u,w) ∈ K.scalar i → v = w) ∧
      ∀ a x y, (a,x) ∈ K.W i → (a,y) ∈ K.W i → ((a,x.1,y.1) ∈ K.scalar i ↔ (a,x,y) ∈ K.graph i)

theorem Detection.scalar (h : Detection V B O) (ha : Access V B O) : ScalarFunctions V B O := by
  obtain ⟨K,hK⟩ := h.sections
  exact ⟨K,hK,fun i => ⟨DulacOmin.Named.names (K.named_scalar i ha),fun _ _ _ _ => K.scalar_unique i hK,
    fun _ _ _ => K.scalar_graph i⟩⟩

end Speissegger.Cycles
