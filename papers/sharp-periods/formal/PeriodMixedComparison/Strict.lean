module

public import PeriodMixedComparison.Filtrations
public import PeriodMixedComparison.Polarization
public import PeriodMixedComparison.Sections

@[expose] public section

/-!
# Strictness is equivalent to agreement of the prescribed flags
-/

namespace SharpPeriods.MixedComparison

open Set Function Filter CategoryTheory AlgebraicGeometry AlgebraicBundle GeometricPeriods GeometricComparison HodgeBundles HodgeComparison

set_option autoImplicit false

noncomputable section

/-!
## Unique factorization through an algebraic subbundle
-/

section cFactor

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable (f : M ⟶ L) (g : N ⟶ L) [Mono g]

def Into := ∀ (U : S.left.Opens), (Map.app f U).range ≤ (Map.app g U).range

variable {f g} (h : Into f g)

def Into.coeff (U : S.left.Opens) : Γ(M,U) →ₗ[Γ(S.left,U)] Γ(N,U) :=
  (LinearEquiv.ofInjective (Map.app g U) (Sheaves.sections_injective g U)).symm.toLinearMap.comp
    ((Map.app f U).codRestrict _ fun v => h U ⟨v,rfl⟩)

theorem Into.coeff_eq (v : Γ(M,U)) : Map.app g U (h.coeff U v) = Map.app f U v :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (Map.app g U) (Sheaves.sections_injective g U)).apply_symm_apply _)

theorem Into.cut {V : S.left.Opens} (i : V ≤ U) (v : Γ(M,U)) :
    h.coeff V (Stalk.cut M i v) = Stalk.cut N i (h.coeff U v) := by
  apply Sheaves.sections_injective g V
  rw [h.coeff_eq,← Map.cut,← Map.cut,h.coeff_eq]

def Into.factor : M ⟶ N := ⟨{
  app U := ModuleCat.ofHom (h.coeff U.unop)
  naturality {U V} f := by
    ext v
    exact h.cut (leOfHom f.unop) v }⟩

theorem Into.comm : h.factor ≫ g = f := by
  refine Scheme.Modules.hom_ext _ _ fun U => ?_
  ext v
  exact h.coeff_eq v

variable (A : M ≅ N) (X : Part M) (Y : Part N)

def Strict := ∀ (U : S.left.Opens), (Map.app X.i U).range.map (Map.app A.hom U) = (Map.app Y.i U).range

theorem strict_into (h : Strict A X Y) : Into (X.i ≫ A.hom) Y.i := by
  intro U
  exact ((moved A X U).trans (h U)).le

theorem strict_symm (h : Strict A X Y) : Strict A.symm Y X := by
  intro U
  rw [← h U,← Submodule.map_comp]
  have he : (Map.app A.symm.hom U).comp (Map.app A.hom U) = LinearMap.id :=
    LinearMap.ext (app_inv A)
  rw [he,Submodule.map_id]

theorem unique_iso (h : Strict A X Y) : ∃! b : X.N ≅ Y.N, b.hom ≫ Y.i = X.i ≫ A.hom := by
  have ha := strict_into A X Y h
  have hb := strict_into A.symm Y X (strict_symm A X Y h)
  let b : X.N ≅ Y.N := {
    hom := ha.factor
    inv := hb.factor
    hom_inv_id := (cancel_mono X.i).mp (by
      rw [Category.assoc,hb.comm,← Category.assoc,ha.comm,Category.assoc,Iso.symm_hom,A.hom_inv_id,
        Category.comp_id,Category.id_comp])
    inv_hom_id := (cancel_mono Y.i).mp (by
      rw [Category.assoc,ha.comm,← Category.assoc,hb.comm,Category.assoc,Iso.symm_hom,A.inv_hom_id,
        Category.comp_id,Category.id_comp]) }
  exact ⟨b,ha.comm,fun _ h' => Iso.ext ((cancel_mono Y.i).mp (h'.trans ha.comm.symm))⟩

end cFactor

/-!
## Strictness is equivalent to agreement of the prescribed flags
-/

section cStrict

open scoped Classical Topology AlgebraicGeometry Schemes
variable {S : Schemes.Space} {M N L : S.left.Modules} {U : S.left.Opens}
variable [Smooth S.hom] {P : Pair S} {D E : Image P} {A : D.M ≅ E.M}
variable {l : ℕ} {depth : Fin l → ℕ}
variable (h : IsComparison E D A) (X : Part D.M) (Y : Part E.M)

include h in
theorem part_iff : Strict A X Y ↔ ∀ x, X.space D.identify x = Y.space E.identify x := by
  let Z := move A X
  constructor
  · intro he x
    have e (U : Op S) : Z.sections U = Y.sections U := (maps A X U).trans (he _)
    rw [← same_space h X x]
    exact le_antisymm (Part.le_space _ Z Y (fun U => (e U).le) x) (Part.le_space _ Y Z (fun U => (e U).ge) x)
  intro he U
  rw [← moved A X U]
  ext a
  rw [flag_iff E,flag_iff E]
  simp only [same_space h,he]

variable (B : Bifiltered D.F depth) (T : Bifiltered E.F depth)

structure Preserves (A : D.M ≅ E.M) : Prop where
  W : ∀ i, Strict A (B.W i) (T.W i)
  G : ∀ p, Strict A (B.G p) (T.G p)
  H : ∀ i j, Strict A (B.H i j) (T.H i j)

include h in
theorem strict_iff : Preserves B T A ↔ flags B = flags T := by
  constructor
  · intro e
    apply Flags.eq
    · exact funext fun x => funext fun i => (part_iff h _ _).mp (e.W i) x
    · exact funext fun x => funext fun i => (part_iff h _ _).mp (e.G i) x
    · exact funext fun x => funext fun i => funext fun j => (part_iff h _ _).mp (e.H i j) x
  intro e
  exact ⟨fun i => (part_iff h _ _).mpr (fun x => congrArg (fun t => t.W x i) e),
    fun p => (part_iff h _ _).mpr (fun x => congrArg (fun t => t.G x p) e),
    fun i j => (part_iff h _ _).mpr (fun x => congrArg (fun t => t.H x i j) e)⟩

theorem strict : Preserves B (transport h B) A :=
  (strict_iff h B _).mpr (flags_eq h B).symm

end cStrict

end
end SharpPeriods.MixedComparison
