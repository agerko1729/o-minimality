module

public import PeriodSpecializationFlags.Split

@[expose] public section

/-!
# Compatibility of the three filtrations on a smooth mixed graph
-/

namespace SharpPeriods.SpecializationFlags

open Set Function SpecializationRelative

set_option autoImplicit false

noncomputable section

/-!
## The coefficient filtrations of the smooth graph module
-/

section f4flags

open scoped AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles
variable {X : Schemes.Space} {M : X.left.Modules} {F : Connection M}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered F depth) (U : Op X)

def weight (i : Fin (l+1)) := flag fun _ => (B.W i).sections U

/-- In descending indices the coefficient of ∂ₜʲ in the left direct
image has Hodge index p + j + 1. -/
def order (p : ℤ) := flag fun j => (B.G (p + j + 1)).sections U
def both (i : Fin (l+1)) (p : ℤ) := weight B U i ⊓ order B U p

theorem together (i : Fin (l+1)) (p : ℤ) :
    both B U i p = flag (fun j => (B.W i).sections U ⊓ (B.G (p + j + 1)).sections U) := by
  ext v
  exact ⟨fun h j => ⟨h.1 j,h.2 j⟩,fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩⟩

theorem rising : Monotone (weight B U) := Fin.monotone_iff_le_succ.mpr
  fun i _ hv j => B.increases i U (hv j)
theorem down : Antitone (fun p => (B.G p).sections U) := antitone_int_of_succ_le (fun p => B.decreases p U)
theorem falling : Antitone (order B U) :=
  fun _ _ h _ hv j => down B U (add_le_add_left (add_le_add_left h _) _) (hv j)
theorem diagonal (p : ℤ) : Antitone (fun j : ℕ => (B.G (p + j + 1)).sections U) :=
  fun i j h => down B U (by omega)

variable (g : Op.ring U) (i : Fin (l+1)) (p : ℤ)
theorem target_maps : MapsTo (target (Op.sections U M) g) (both B U i p) (both B U i p) :=
  fun _ h => ⟨flag_target g _ antitone_const h.1,flag_target g _ (diagonal B U p) h.2⟩

theorem raises : MapsTo (up (Op.ring U) (Op.sections U M)) (both B U i p) (both B U i (p-1)) := by
  rw [together,together]
  intro v hv j
  cases j with
  | zero => rw [up_zero];exact Submodule.zero_mem _
  | succ j =>
    rw [up_next]
    dsimp only
    rw [show p-1 + (↑(j+1):ℤ) + 1 = p + j + 1 by omega]
    exact hv j

theorem griffiths (d : Derivation ℂ (Op.ring U) (Op.ring U)) :
    MapsTo (along (F.affine U) g d) (both B U i p) (both B U i (p-1)) := by
  intro v hv
  have ht := raises B U i p hv
  rw [together] at ht ⊢
  intro j
  rw [apply_along]
  apply Submodule.sub_mem _ _ (Submodule.smul_mem _ _ (ht j))
  refine ⟨(B.stable i).mem _ _ U d (hv.1 j),?_⟩
  have h := (B.griffiths (p+j)).mem _ _ U d (hv.2 j)
  change (F.affine U).apply d (v j) ∈ (B.G (p-1+j+1)).sections U
  rwa [show p-1+(j:ℤ)+1 = p+j by omega]

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
theorem divide (A : KM (F.affine U) g) {a : ℚ} (ha : 0 < a) :
    BijOn (target (Op.sections U M) g) (↑(A.V a ⊓ both B U i p)) (↑(A.V (a+1) ⊓ both B U i p)) := by
  have _ := SpecializationSheaf.finite M U
  have _ := SpecializationSheaf.projective M U
  rw [together]
  apply SpecializationAffine.verified.strict _ _ A _ _ _ _ ha
  · exact fun _ _ h => inf_le_inf_left _ (diagonal B U p h)
  exact fun _ => saturated_inf g (SpecializationSheaf.saturated _ _ _) (SpecializationSheaf.saturated _ _ _)

end f4flags

/-!
## Distributivity of induced filtrations
-/

section f4cube

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

def Compatible (W F V : Submodule R M) : Prop :=
  W ⊓ (F ⊔ V) = (W ⊓ F) ⊔ (W ⊓ V) ∧
  (W ⊔ F) ⊓ (W ⊔ V) = W ⊔ (F ⊓ V)

theorem Projects.complement {P : Module.End R M} {W U : Submodule R M}
    (h : Projects P W) (k : MapsTo P U U) {x : M} (hx : x ∈ W ⊔ U) : x - P x ∈ U := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,h.fixes a ha,add_sub_add_left_eq_sub]
  exact U.sub_mem hb (k hb)

theorem Projects.compatible {P : Module.End R M} {W F V : Submodule R M}
    (h : Projects P W) (k : MapsTo P F F) (l : MapsTo P V V) : Compatible W F V := by
  constructor
  · refine le_antisymm (fun x hx => ?_) (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right))
    obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hx.2
    rw [← h.fixes x hx.1,← he,map_add]
    exact Submodule.add_mem_sup ⟨h.into a,k ha⟩ ⟨h.into b,l hb⟩
  refine le_antisymm (fun x hx => ?_) (le_inf (sup_le_sup_left inf_le_left _) (sup_le_sup_left inf_le_right _))
  exact Submodule.mem_sup.mpr ⟨P x,h.into x,x-P x,⟨h.complement k hx.1,h.complement l hx.2⟩,by abel⟩

variable [Algebra ℂ R] {g : R} {F : FormalConnection.Flat R M}
  [Algebra.Smooth ℂ R] [Module.Finite R M] (A : KM F g) (p : Module.End R M)

theorem maps (a : ℚ) : MapsTo (jet p) (A.V a) (A.V a) := by
  rw [SpecializationAffine.formula A]
  exact Submodule.map_le_iff_le_comap.mp (map_tensor (SpecializationAffine.functions g) p a)

theorem later (a : ℚ) : MapsTo (jet p) (above A a) (above A a) := by
  obtain ⟨b,_,e⟩ := gap A a
  rw [e]
  exact maps A p b

end f4cube

/-!
## Compatibility of the three filtrations on a smooth mixed graph
-/

section f4shape

open scoped AlgebraicGeometry Classical
open CategoryTheory AlgebraicGeometry AlgebraicBundle HodgeBundles GeometricPeriods
variable {X : Schemes.Space} [Smooth X.hom] {P : Pair X} {D : Image P}
    {l : ℕ} {depth : Fin l → ℕ} (B : Bifiltered D.F depth) (t : Hodge.Decomposition.Graded D.identify B)
    (U : Op X) (i : Fin (l+1))

def Splits (p : Module.End (Op.ring U) (Op.sections U D.M)) : Prop :=
  Projects (jet p) (weight B U i) ∧
  (∀ j, MapsTo (jet p) (weight B U j) (weight B U j)) ∧
  (∀ k, MapsTo (jet p) (order B U k) (order B U k)) ∧
  (∀ (g : Op.ring U) (A : KM (D.F.affine U) g) a,
    MapsTo (jet p) (A.V a) (A.V a) ∧ MapsTo (jet p) (above A a) (above A a))

include t
theorem weight_top : weight B U (Fin.last l) = ⊤ := by
  refine top_unique (fun v _ j => ?_)
  change v j ∈ weights B U (Fin.last l)
  rw [last B t]
  exact Submodule.mem_top

theorem weight_bot : weight B U 0 = ⊥ := by
  refine bot_unique fun v hv => Finsupp.ext fun j => ?_
  have h : v j ∈ weights B U 0 := hv j
  rw [first B t] at h
  exact h

theorem split : ∃ p,Splits B U i p := by
  have _ := SpecializationSheaf.finite D.M U
  obtain ⟨p,hp,hf⟩ := adapted B t U i
  have he : Projects (jet p) (weight B U i) :=
    ⟨fun v j => hp.into (v j),fun v hv => Finsupp.ext fun j => hp.fixes _ (hv j)⟩
  refine ⟨p,he,fun j v hv => ?_,fun k v hv j => hf _ (hv j),fun g A a => ⟨maps A p a,later A p a⟩⟩
  rcases le_total i j with h|h
  · exact rising B U h (he.into v)
  rwa [he.fixes _ (rising B U h hv)]

theorem compatible (k : ℤ) (g : Op.ring U) (A : KM (D.F.affine U) g) (a : ℚ) :
    Compatible (weight B U i) (order B U k) (A.V a) ∧ Compatible (weight B U i) (order B U k) (above A a) := by
  obtain ⟨p,hp,_,hf,hv⟩ := split B t U i
  exact ⟨hp.compatible (hf k) (hv g A a).1,hp.compatible (hf k) (hv g A a).2⟩

end f4shape

end
end SharpPeriods.SpecializationFlags
