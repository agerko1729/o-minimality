module

public import PeriodRelativeBettiTravel.Augmented

@[expose] public section

/-!
# Descent across a square of equivalences on homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory Set Cycles.Chains Cycles.Transport

namespace Augmented

variable {N k : ℕ} {L D : Diagram.System (shape N)} {X Y : TopCat.{0}}
  {A : Set X} {B : Set Y} {p : ∀ j, C(L.X j,X)} {q : ∀ j, C(D.X j,Y)}
  (h : Augmented D B q)

def value (k : ℕ) (v : D.H k) : (relative B).opcycles k :=
  Quotient.lift (fun x : D.cycles k => residue B k (project D q k x))
    (fun x y he => sub_eq_zero.mp (by
      rw [← map_sub,← map_sub]
      exact h.bounds _ he)) v

theorem on_cycle (x : D.cycles k) : h.value k (D.project k x) = residue B k (project D q k x) := rfl

variable (t : Resolves L A p k) (f : L.Morphism D) (g : pair A ⟶ pair B)
  (he : ∀ j x, underlying g (p j x) = q j (f.map j x))

include he in
theorem natural (v : L.H k) :
    h.value k (f.classes k v) = Cycles.Chains.image B k ((Cycles.Transport.singular k).map g (t.classes v)) := by
  obtain ⟨x,rfl⟩ := L.project_surjective k v
  rw [f.on_class,h.on_cycle]
  have hv := (t.represents x).map g
  rwa [Pair.natural f (underlying g) he] at hv

include h t he in
theorem push (hf : Function.Surjective (f.classes k)) (hg : Function.Bijective ((Cycles.Transport.singular k).map g)) :
    Resolves D B q k := by
  refine ⟨fun hx => h.cycles ⟨_,hx⟩,h.bounds _,?_,?_⟩
  · intro x hx hz
    let u : D.cycles k := ⟨x,hx⟩
    obtain ⟨v,hv⟩ := hf (D.project k u)
    obtain ⟨z,rfl⟩ := L.project_surjective k v
    have hw := h.natural t f g he (L.project k z)
    rw [hv,h.on_cycle] at hw
    have hr : (Cycles.Transport.singular k).map g (t.classes (L.project k z)) = 0 :=
      image_injective B k (hw.symm.trans (hz.trans (map_zero _).symm))
    have hall : t.classes (L.project k z) = 0 := hg.1 (hr.trans (map_zero _).symm)
    have hb := t.represents z
    rw [hall] at hb
    have hd : f.lift z.1 ∈ D.boundaries k := f.boundary (Computes.kernel t z.2 (hb.trans (map_zero _)))
    rw [f.on_class,D.class_eq] at hv
    have hh := (D.boundaries k).sub_mem hd hv
    change f.lift z.val - (f.lift z.val - x) ∈ D.boundaries k at hh
    rwa [sub_sub_cancel] at hh
  intro v
  obtain ⟨w,rfl⟩ := hg.2 v
  obtain ⟨z,hz,he'⟩ := Computes.onto t w
  exact ⟨f.lift z,f.cycle hz,by rw [← Pair.natural f (underlying g) he];exact he'.map g⟩

end Augmented

end SharpPeriods.Hyperdescent.Pair
