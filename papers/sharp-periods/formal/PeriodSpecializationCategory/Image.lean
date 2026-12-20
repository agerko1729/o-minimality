module

public import PeriodSpecializationCategory.Uniqueness

@[expose] public section

/-!
# Uniqueness of the supported kernel on a hypersurface
-/

namespace SharpPeriods.SpecializationCategory

open CategoryTheory Limits SpecializationModules SpecializationCycles SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## The essential image of the underlying differential modules
-/

section Image

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    {P Q : Differential A} {D : Family}

/-- Membership in the essential image of the realization, independently
of the names of the modules and their coordinates. -/
def Realized (D : Family) : SpecializationModules.Class :=
  fun P => ∃ Q, Member D Q ∧ Nonempty (Isomorphism P Q)

theorem realized (hp : Member D P) : Realized D P :=
  ⟨P,hp,⟨⟨.refl A P.sections,fun _ _ => rfl⟩⟩⟩

def Isomorphism.trans {S : Differential A} (f : Isomorphism P Q) (g : Isomorphism Q S) :
    Isomorphism P S where
  map := f.map.trans g.map
  horizontal u x := by rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,f.horizontal,g.horizontal]

theorem Realized.transfer (hp : Realized D P) (f : Isomorphism Q P) : Realized D Q := by
  obtain ⟨T,ht,⟨g⟩⟩ := hp
  exact ⟨T,ht,⟨f.trans g⟩⟩

variable (H : Operations D) [Algebra.Smooth ℂ A] {k : ℕ}

include H in
theorem Realized.pullback [Algebra.Smooth ℂ B] (hp : Realized D P) (F : Frame ℂ A (Fin k))
    {f : A →ₐ[ℂ] B} {Y : Differential B} (h : Pullback f P Y) : Realized D Y := by
  obtain ⟨T,ht,⟨g⟩⟩ := hp
  obtain ⟨Q,hq,hb⟩ := H.pullback ht F f
  have he : Pullback f P Q := by simpa only [AlgHom.comp_id] using g.pullback.comp hb
  exact ⟨Q,hq,unique F h he⟩

include H in
theorem Realized.admitted (hp : Realized D P) {n r : ℕ} {S : Forms A n r} (M : Model P S) :
    Admitted (Member D) P k := by
  obtain ⟨T,ht,⟨g⟩⟩ := hp
  intro B _ _ _
  obtain ⟨U,hu,hq⟩ := H.ordinary.admitted ht (g.model M) k B
  exact ⟨U,hu,by simpa only [AlgHom.comp_id] using g.pullback.comp hq⟩

end Image

/-!
## Uniqueness of the supported kernel on a hypersurface
-/

section Tor

open scoped SpecializationCycles

variable {A : Type} [CommRing A] [Algebra ℂ A] {g : A} {P T : Differential A}
  {Q Y : Differential (Cut g)} (f : Isomorphism P T) (j : TorOne P g Q) (k : TorOne T g Y)

def torMap : TorOne T g Q where
  i := f.map.toLinearMap.comp j.i
  injective := f.map.injective.comp j.injective
  range := by
    ext x
    obtain ⟨y,rfl⟩ := f.map.surjective x
    change (∃ z, f.map (j.i z) = f.map y) ↔ g • f.map y = 0
    rw [← map_smul,map_eq_zero_iff _ f.map.injective]
    simp only [f.map.injective.eq_iff]
    exact SetLike.ext_iff.mp j.range y
  horizontal u hu v hv x := by
    change f.map (j.i _) = T.connection.apply u (f.map (j.i x))
    rw [j.horizontal u hu v hv,f.horizontal]

def torEquiv : Q.sections ≃ₗ[A] Y.sections :=
  embedEquiv (torMap f j).injective k.injective ((torMap f j).range.trans k.range.symm)

theorem torEquiv_apply (x : Q.sections) : k.i (torEquiv f j k x) = (torMap f j).i x :=
  embedEquiv_apply (torMap f j).injective k.injective ((torMap f j).range.trans k.range.symm) x

def torIso [Algebra.Smooth ℂ A] (d : Derivation ℂ A A) (hd : d g = 1) : Isomorphism Q Y where
  map := LinearEquiv.ofBijective
    { toFun := torEquiv f j k
      map_add' := map_add _
      map_smul' a x := by
        obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
        exact (torEquiv f j k).map_smul b x } (torEquiv f j k).bijective
  horizontal v x := by
    obtain ⟨u,hu,he⟩ := lift_field g d hd v
    apply k.injective
    change k.i (torEquiv f j k (Q.connection.apply v x)) = k.i (Y.connection.apply v (torEquiv f j k x))
    rw [torEquiv_apply,k.horizontal u hu v he,(torMap f j).horizontal u hu v he,torEquiv_apply]

theorem Realized.tor [Algebra.Smooth ℂ A] {D : Family} (H : Operations D) (hp : Realized D P)
    (d : Derivation ℂ A A) (hd : d g = 1) (hj : Nonempty (TorOne P g Q)) : Realized D Q := by
  obtain ⟨T,ht,⟨f⟩⟩ := hp
  obtain ⟨Y,_,hy,_,⟨k⟩,_⟩ := H.slice ht g d hd
  exact ⟨Y,hy,⟨torIso f hj.some k d hd⟩⟩

end Tor

end
end SharpPeriods.SpecializationCategory
