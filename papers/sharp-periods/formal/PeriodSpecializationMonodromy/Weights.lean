module

public import PeriodRelativeMonodromy.Theorem

@[expose] public section

/-!
# The induced weight and Hodge steps on the rational grade
-/

namespace SharpPeriods.SpecializationMonodromy

open Set Function SpecializationRelative SpecializationPiece SpecializationFlags

set_option autoImplicit false

noncomputable section

/-!
## Induced filtrations and weight projectors on a specialization grade
-/

section moind

variable {R M : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup M] [Module R M]
  {F : FormalConnection.Flat R M} {g : R} (A : KM F g) (a : ℚ)

theorem induced_mono : Monotone (induced A a) := fun _ _ h =>
  Submodule.comap_mono (Submodule.map_mono (inf_le_inf_right _ h))

theorem induced_top : induced A a ⊤ = ⊤ := by
  refine top_unique (fun w _ => ?_)
  obtain ⟨v,hv,rfl⟩ := surjective A a w
  exact marked A a hv Submodule.mem_top

theorem induced_bot : induced A a ⊥ = ⊥ := by
  refine bot_unique (fun w hw => ?_)
  obtain ⟨v,hv,he,rfl⟩ := lift A a hw
  apply (zero _ _ _).mpr
  exact (show (⊥ : Submodule R (Jet M)) ≤ _ from bot_le) hv

variable {p : Module.End R (Jet M)} (h : Arrow A A a a p) {W : Submodule R (Jet M)}
  (q : SpecializationFlags.Projects p W)

include q in
theorem projects : SpecializationFlags.Projects h.map (induced A a W) := by
  constructor
  · intro w
    obtain ⟨v,hv,rfl⟩ := surjective A a w
    exact marked A a (h.low hv) (q.into v)
  intro w hw
  obtain ⟨v,hv,he,rfl⟩ := lift A a hw
  exact Subtype.ext (congrArg (above A a).mkQ (q.fixes v hv))

include h q in
theorem intersection {U : Submodule R (Jet M)} (u : MapsTo p U U) :
    induced A a (W ⊓ U) = induced A a W ⊓ induced A a U := by
  refine le_antisymm (le_inf (induced_mono _ _ inf_le_left) (induced_mono _ _ inf_le_right)) (fun v hv => ?_)
  rw [← (projects _ _ h q).fixes v hv.1]
  exact h.into (U := U) (V := W ⊓ U) (fun x hx => ⟨q.into x,u hx⟩) hv.2

theorem tangent {U V : Submodule R (Jet M)} (d : Derivation ℂ R R)
    (u : MapsTo (along F g d) U V) : MapsTo ((connection A a).apply d) (induced A a U) (induced A a V) := by
  intro w hw
  obtain ⟨v,hv,he,rfl⟩ := lift A a hw
  exact marked A a ((A.stable a).fields d he) (u hv)

end moind

/-!
## The induced weight and Hodge steps on the rational grade
-/

section moweight

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {E : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered E.F depth) (t : Hodge.Decomposition.Graded E.identify B)
    {U : Op S} {g : Op.ring U} (A : KM (E.F.affine U) g) (a : ℚ)

def W (i : Fin (l+1)) := induced A a (weight B U i)
def H (p : ℤ) := induced A a (order B U p)
def M (c : Fin l → ℤ) := RelativeMonodromy.relative (N A a) (W B A a) c

theorem increasing : Monotone (W B A a) := (induced_mono _ _).comp (SpecializationFlags.rising B U)
theorem decreasing : Antitone (H B A a) := (induced_mono _ _).comp_antitone (SpecializationFlags.falling B U)

include t
theorem first : W B A a 0 = ⊥ := by rw [W,weight_bot B t,induced_bot]
theorem last : W B A a (Fin.last l) = ⊤ := by rw [W,weight_top B t,induced_top]

theorem splits : RelativeMonodromy.Split (N A a) (W B A a) := by
  intro i
  have _ := SpecializationSheaf.finite E.M U
  obtain ⟨p,hp,_⟩ := split B t U i
  refine ⟨SpecializationPiece.map A A a p,projects A a (SpecializationPiece.preserves A A a p) hp,
    fun v => LinearMap.congr_fun (n_natural A A a p) v⟩

theorem simultaneous (i : Fin (l+1)) (p : ℤ) :
    induced A a (both B U i p) = W B A a i ⊓ H B A a p := by
  have _ := SpecializationSheaf.finite E.M U
  obtain ⟨u,hu,_,hp,_⟩ := split B t U i
  exact intersection A a (SpecializationPiece.preserves A A a u) hu (hp p)

end moweight

end
end SharpPeriods.SpecializationMonodromy
