module

public import PeriodRelativeBettiImage.Lift
public import PeriodRelativeBettiImage.Germs

@[expose] public section

/-!
# Sheafification of a comparison on a neighborhood basis
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite TopCat.Presheaf

variable {X : TopCat.{0}} {F G : Psh X} (f : F ⟶ G)

theorem local_stalk (x : X) (h : ∀ U : Opens X, x ∈ U →
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ IsIso (f.app (op V))) : IsIso ((stalkFunctor Mod x).map f) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · refine (injective_iff_map_eq_zero ((stalkFunctor Mod x).map f).hom).mpr fun a ha => ?_
    obtain ⟨U,hU,v,rfl⟩ := F.exists_germ_eq a
    have e : G.germ U x hU (f.app (op U) v) = G.germ U x hU 0 :=
      (stalkFunctor_map_germ_apply U x hU f v).symm.trans (ha.trans (map_zero _).symm)
    obtain ⟨W,hW,i,j,eq⟩ := G.germ_eq x hU hU _ _ e
    obtain ⟨V,hV,l,hf⟩ := h W hW
    let g := (homOfLE l ≫ i).op
    have he : f.app (op V) (F.map g v) = 0 := by
      rw [show f.app (op V) (F.map g v) = G.map g (f.app (op U) v) from
        ConcreteCategory.congr_hom (f.naturality g) v]
      change G.map (i.op ≫ (homOfLE l).op) _ = _
      rw [Functor.map_comp,ConcreteCategory.comp_apply,eq,map_zero,map_zero]
    have h₀ := ((ConcreteCategory.isIso_iff_bijective _).mp hf).1 (he.trans (map_zero _).symm)
    exact (F.germ_res_apply (homOfLE l ≫ i) _ hV _).symm.trans
      ((congrArg (F.germ V x hV) h₀).trans (map_zero _))
  · intro a
    obtain ⟨U,hU,v,rfl⟩ := G.exists_germ_eq a
    obtain ⟨V,hV,l,hf⟩ := h U hU
    obtain ⟨b,hb⟩ := ((ConcreteCategory.isIso_iff_bijective _).mp hf).2 (cut G l v)
    exact ⟨F.germ V x hV b,(stalkFunctor_map_germ_apply V x hV f b).trans
      ((congrArg (G.germ V x hV) hb).trans (G.germ_res_apply (homOfLE l) _ _ _))⟩

theorem local_iso (h : ∀ (x : X) (U : Opens X), x ∈ U →
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ IsIso (f.app (op V))) : IsIso ((sheafify X).map f) := by
  apply (isIso_iff_stalkFunctor_map_iso (X := X) _).mpr
  intro x
  let A := stalkFunctor Mod x
  let _ : IsIso (A.map f) := local_stalk f x (h x)
  let _ : IsIso (A.map (toSheafify (J X) F)) := stalkFunctor_map_unit_toSheafify_isIso x _ _
  let _ : IsIso (A.map (toSheafify (J X) G)) := stalkFunctor_map_unit_toSheafify_isIso x _ _
  have e : A.map (toSheafify (J X) F) ≫ A.map (sheafifyMap (J X) f) =
      A.map f ≫ A.map (toSheafify (J X) G) := by
    rw [← Functor.map_comp,← Functor.map_comp,← toSheafify_naturality]
  exact IsIso.of_isIso_fac_left e

theorem local_quasi {K L : CochainComplex (Psh X) ℕ} (g : K ⟶ L)
    (h : ∀ (x : X) (U : Opens X), x ∈ U → ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ QuasiIso ((on V).map g)) :
    QuasiIso ((sheafN X).map g) := by
  refine ⟨fun n => (exact_at (sheafify X) g n).mpr (local_iso _ fun x U hx => ?_)⟩
  obtain ⟨V,hV,l,hv⟩ := h x U hx
  exact ⟨V,hV,l,(exact_at (sections V) g n).mp ((quasiIso_iff _).mp hv n)⟩

end SharpPeriods.RelativeBetti.Image
