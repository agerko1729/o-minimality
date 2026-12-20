module

public import PeriodSmoothDescent.Affine

@[expose] public section

/-!
# An open subset of one frame and an arbitrary frame of its localization
-/

namespace SharpPeriods.SmoothDescent

open Set Function AlgebraicBundleLine

set_option autoImplicit false

noncomputable section

/-!
## Tame pullback on actual complex points
-/

section dPoints

open AffineRings AlgebraicBundleSheet Cycles.Chains Stokes.Description
open scoped AffineRings

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
  (E : Emb R) (F : Emb S) (f : R →ₐ[ℂ] S)

def pre : C(Pt S,Pt R) := ⟨fun x => x.comp f,continuous_pre f⟩

theorem relation : Stokes.Relation (fun x y => E.pre F f x = y) := by
  intro k u v hu hv
  have h := ((E.pre_poly F f).pre (Volumes.Copy.left F.dim E.dim)).eqv
    (Tuple.copy (Volumes.Copy.right F.dim E.dim))
  have hp := h.pull (hu.append hv)
  exact hp.of_iff fun z => by
    change E.pre F f (Boxes.initial (Fin.append (u z) (v z))) = Boxes.suffix (Fin.append (u z) (v z)) ↔ _
    rw [Boxes.initial_append,Boxes.suffix_append]

theorem tame_forward {k : ℕ} {σ : Simp (Pt S) k} (h : σ ∈ tame (frame F).map k) :
    (pre f).comp σ ∈ tame (frame E).map k := by
  apply Stokes.tame_of_defined
  refine (Stokes.defined_of_tame h).along (P := fun x y => E.pre F f x = y) (relation E F f) fun x y => ?_
  change E.pre F f (F.store (σ x)) = y ↔ y = E.store ((σ x).comp f)
  rw [E.pre_store,eq_comm]

theorem tame_back (he : Injective (pre f)) {k : ℕ} {σ : Simp (Pt S) k}
    (h : (pre f).comp σ ∈ tame (frame E).map k) : σ ∈ tame (frame F).map k := by
  apply Stokes.tame_of_defined
  have hj : Stokes.Relation (fun x y => y ∈ F.locus ⊥ ∧ E.pre F f y = x) :=
    fun hu hv => ((F.described ⊥).pull hv).both (relation E F f hv hu)
  refine (Stokes.defined_of_tame h).along (P := fun x y => y ∈ F.locus ⊥ ∧ E.pre F f y = x) hj fun x y => ?_
  change (y ∈ F.locus ⊥ ∧ E.pre F f y = E.store ((σ x).comp f)) ↔ y = F.store (σ x)
  constructor
  · rintro ⟨hy,hu⟩
    obtain ⟨z,_,rfl⟩ := F.locus_iff.mp hy
    rw [E.pre_store] at hu
    exact congrArg F.store (he (E.injective hu))
  · rintro rfl
    exact ⟨F.store_mem bot_le,E.pre_store F f _⟩

def bettiMap : Map (cochains E univ) (cochains F univ) :=
  Cochains.pull (pre f) (fun _ _ h => ⟨fun _ => mem_univ _,tame_forward E F f h.2⟩)

end dPoints

/-!
## An open subset of one frame and an arbitrary frame of its localization
-/

section dIdentify

open AffineRings AlgebraicBundleSheet Cycles.Chains Subcover
open scoped AffineRings
variable {R : Type} [CommRing R] [Algebra ℂ R] (E : Emb R) {t : R} (F : Emb (Loc t))

def forward : Map (piece E t) (cochains F univ) :=
  Cochains.pull (pre (put ℂ t)) (fun _ σ h =>
    ⟨fun x => ((AffineRings.Away.homeo t (Loc t)) (σ x)).prop,tame_forward E F _ h.2⟩)

theorem included : Injective (pre (put ℂ t)) := (AffineRings.Away.embedding t (Loc t)).injective

def simplex {k : ℕ} (σ : (kind E (basic t)).pick k) : Simp (Pt (Loc t)) k :=
  ContinuousMap.comp ⟨_,(AffineRings.Away.homeo t (Loc t)).symm.continuous⟩
    (Cochains.internal (basic t) ⟨σ.val,σ.prop.1⟩)

theorem forward_simplex {k : ℕ} (σ : (kind E (basic t)).pick k) :
    (pre (put ℂ t)).comp (simplex E σ) = σ.val := by
  apply ContinuousMap.ext
  intro x
  exact congrArg Subtype.val ((AffineRings.Away.homeo t (Loc t)).apply_symm_apply ⟨σ.val x,σ.prop.1 x⟩)

def sent {k : ℕ} (σ : (kind E (basic t)).pick k) : (kind F univ).pick k :=
  ⟨simplex E σ,fun _ => mem_univ _,tame_back E F (put ℂ t) included (by rw [forward_simplex]; exact σ.prop.2)⟩

def backward : Map (cochains F univ) (piece E t) where
  f := { toFun := fun v k σ => v k (sent E F σ)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl }
  chain w := by funext k σ; cases k <;> rfl

theorem back_forward (v : (piece E t).E) : (backward E F).f ((forward E F).f v) = v :=
  funext fun k => funext fun σ => congrArg (v k) (Subtype.ext (forward_simplex E σ))

theorem forward_back (v : (cochains F univ).E) : (forward E F).f ((backward E F).f v) = v := by
  funext k σ
  refine congrArg (v k) (Subtype.ext (ContinuousMap.ext fun x => ?_))
  exact (AffineRings.Away.homeo t (Loc t)).symm_apply_apply (σ.val x)

theorem back_bijective : Bijective (backward E F).f :=
  ⟨LeftInverse.injective (forward_back E F),RightInverse.surjective (back_forward E F)⟩

theorem there (v) : (forward E F).f ((whole E t).f v) = (bettiMap E F (put ℂ t)).f v := rfl

theorem further {s : R} (G : Emb (Loc s)) (h : s ∣ t) (v) :
    (forward E F).f ((openMap E h).f v) = (bettiMap G F (enlarge ℂ h)).f ((forward E G).f v) := by
  funext k σ
  refine congrArg (v k) (Subtype.ext (ContinuousMap.ext fun x => ?_))
  change (σ.val x).comp (put ℂ t) = ((σ.val x).comp (enlarge ℂ h)).comp (put ℂ s)
  rw [AlgHom.comp_assoc,enlarge_comp]

end dIdentify

end
end SharpPeriods.SmoothDescent
