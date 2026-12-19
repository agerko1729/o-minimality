module

public import PeriodSchemes.Piece

@[expose] public section

/-!
# The complete overlap as finitely many regular changes of coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open MvPolynomial

namespace Chart

variable {X : Space} (C D : Chart X)
  (E : AffineRings.Affine C.ring) (F : AffineRings.Affine D.ring)

/-- These finitely many fractions describe exactly the whole
overlap. Affineness of the overlap is unnecessary. -/
theorem exists_change :
    ∃ P : Cech.ComplexMap (values E ⊥) (values F ⊥),
      ∀ x z, P.identifies (coords E x) z ↔ ∃ y, D.map y = C.map x ∧ coords F y = z := by
  have _ : IsNoetherianRing C.ring := isNoetherianRing_of_surjective _ _ E.π.toRingHom E.onto
  obtain ⟨S,hs,hall⟩ := finite_cover C.enter D.enter
  let e := (Fintype.equivFin S).symm
  let p i := C.piece D E F (e i).val (hs _ (e i).2)
  have land i x (hx : eval (coords E x) (p i).den ≠ 0) :
      ∃ y, D.map y = C.map x ∧ (p i).value (coords E x) = coords F y :=
    C.lands D E F _ _ x hx
  let P : Cech.ComplexMap (values E ⊥) (values F ⊥) := {
    count := _
    piece := p
    landing := by
      rintro i _ ⟨x,_,rfl⟩ hx
      obtain ⟨y,_,he⟩ := land i x hx
      rw [he]
      exact coords_in _ _
    agrees := by
      rintro i j _ ⟨x,_,rfl⟩ hi hj
      obtain ⟨y,hy,he⟩ := land i x hi
      obtain ⟨z,hz,hf⟩ := land j x hj
      exact he.trans ((congrArg _ (D.embedding.injective (hy.trans hz.symm))).trans hf.symm) }
  refine ⟨P,fun x z => ?_⟩
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨y,hy,hp⟩ := land i x hi
    exact ⟨y,hy,hp.symm.trans he⟩
  rintro ⟨y,hy,rfl⟩
  obtain ⟨d,hd,hx⟩ := (hall x).mp ⟨specMap y,hy⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨d,hd⟩
  have hv : eval (coords E x) (p i).den ≠ 0 := (C.valid D E F _ _ x).mpr (by rwa [hi])
  obtain ⟨w,hw,hp⟩ := land i x hv
  exact ⟨i,hv,hp.trans (congrArg _ (D.embedding.injective (hw.trans hy.symm)))⟩

def changes := (C.exists_change D E F).choose

theorem changes_iff (x : Character C.ring) (z : Sphere.CSpace F.number) :
    (C.changes D E F).identifies (coords E x) z ↔ ∃ y, D.map y = C.map x ∧ coords F y = z :=
  (C.exists_change D E F).choose_spec x z

theorem identifies (x : Character C.ring) (y : Character D.ring) :
    (C.changes D E F).identifies (coords E x) (coords F y) ↔ C.map x = D.map y := by
  rw [changes_iff]
  exact ⟨fun ⟨_,h,h'⟩ => h.symm.trans (congrArg D.map (coords_inj _ h')),fun h => ⟨_,h.symm,rfl⟩⟩

end Chart
end SharpPeriods.Schemes
