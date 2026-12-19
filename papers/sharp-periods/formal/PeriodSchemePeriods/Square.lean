module

public import PeriodSchemePeriods.Betti
public import PeriodSchemes.Slots

@[expose] public section

/-!
# Pushforward commutes with the Betti comparison in affine coordinates
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

namespace CoverMap

variable {m : ℕ} {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {X Y Z W : Space}
  {p : X ⟶ affine K} {f : Y ⟶ X} {C : Cover X m}
  {q : Z ⟶ affine L} {g : W ⟶ Z} {D : Cover Z m} {u : K →ₐ[ℂ] L}
  (h : CoverMap p f C q g D u)
  (E : AffineRings.Affine K) (F : AffineRings.Affine L)

theorem target_char (s : Point (affine L)) : algebraMapOf (target (u := u) s) = (algebraMapOf s).comp u := by
  apply spec_inj
  rw [spec_recover,spec_comp,spec_recover]
  rfl

theorem points_slot (x : Point Z) : algebraMapOf (along h.proj x ≫ p) = (algebraMapOf (x ≫ q)).comp u := by
  apply spec_inj
  rw [spec_recover,spec_comp,spec_recover]
  unfold along
  rw [Category.assoc,h.slot,Category.assoc]

variable (b : Character L) (a : Character K) (he : a = b.comp u)

include he in
theorem to_slot (x : (bundle q F g).space (F.store b)) :
    along h.proj x.val ∈ (bundle p E f).locus (E.store a) := by
  have hb : algebraMapOf (x.val ≫ q) = b := F.injective x.2
  change E.store (algebraMapOf (along h.proj x.val ≫ p)) = E.store a
  rw [points_slot,hb,he]

def stored : (bundle q F g).fiber (F.store b) ⟶ (bundle p E f).fiber (E.store a) :=
  ofMap ⟨fun x => ⟨along h.proj x.val,h.to_slot E F b a he x⟩,
    ((continuous_along h.proj).comp continuous_subtype_val).subtype_mk _⟩ (fun _ hx => h.marked hx)

variable (s : Point (affine L))

def inSlots : (bundle q F g).fiber (atSlot s F) ⟶ (bundle p E f).fiber (atSlot (target (u := u) s) E) :=
  h.stored E F (algebraMapOf s) (algebraMapOf (target (u := u) s)) (target_char s)

theorem commutes : h.onPair s ≫ (pairIso p (target (u := u) s) f E).hom =
    (pairIso q s g F).hom ≫ h.inSlots E F s := by
  apply pair_ext
  ext x
  exact Subtype.ext (h.applies _ x)

theorem between (k : ℕ) (c : betti q g s k) :
    bettiEquiv p (target (u := u) s) f E k (h.push s k c) =
      (singular k).map (h.inSlots E F s) (bettiEquiv q s g F k c) := by
  let H := singular k
  change (H.map (h.onPair s) ≫ H.map (pairIso p _ f E).hom) c =
    (H.map (pairIso q s g F).hom ≫ H.map (h.inSlots E F s)) c
  rw [← Functor.map_comp,← Functor.map_comp,commutes]

end CoverMap
end SharpPeriods.Schemes
