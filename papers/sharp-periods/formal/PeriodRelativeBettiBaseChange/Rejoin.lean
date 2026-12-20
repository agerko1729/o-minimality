module

public import PeriodRelativeBettiBaseChange.Germs
public import PeriodRelativeBettiExact.Natural
public import PeriodCycles.Travel

@[expose] public section

/-!
# Stalk comparison via compatible relative homotopies of nested inverse images
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.BaseChange

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite LongExact
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

theorem concord {P Q : TopPair.{0}} {f g : P ⟶ Q} {k : ℕ}
    (h : (Cycles.Transport.singular k).map f = (Cycles.Transport.singular k).map g) :
    (contra k).map f.op = (contra k).map g.op := by
  have eq : RelativeBetti.pull k f = RelativeBetti.pull k g := congrArg (fun m => m.hom.dualMap) h
  ext x
  apply (Scalar.injective P k).comp (Scalar.identify ℚ P k).injective
  exact (Scalar.include_natural P k f x).trans
    ((DFunLike.congr_fun eq _).trans (Scalar.include_natural P k g x).symm)

variable {S : Schemes.Space} [LocallyOfFiniteType S.hom] (A : Position S) (x : Schemes.Point S)

def Rejoins := ∀ (U : Opens (Schemes.Point S)) (hx : x ∈ U),
  ∃ (V : Opens (Schemes.Point S)) (hv : x ∈ V) (j : V ⟶ U) (f : A.fiber x ⟶ A.pre.obj (op V)),
    f ≫ A.restrict hv = 𝟙 _ ∧ A.restrict hx ≫ f = A.pre.map j.op

theorem Rejoins.good (h : Rejoins A x) : Good A x := by
  apply (iff_before A x).mpr
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro z hz
    obtain ⟨U,hx,v,rfl⟩ := (pre A).exists_germ_eq z
    obtain ⟨V,hv,j,f,_,he⟩ := h U hx
    have eq : A.restrict hx v = 0 := (read_germ A hx v).symm.trans hz
    have hr : (pre A).map j.op v = 0 := (ConcreteCategory.congr_hom he v).symm.trans ((congrArg f eq).trans (map_zero _))
    rw [← (pre A).germ_res_apply j x hv v,hr,map_zero]
    rfl
  intro z
  obtain ⟨V,hv,_,f,he,_⟩ := h ⊤ (Set.mem_univ _)
  exact ⟨_,(read_germ A hv (f z)).trans (ConcreteCategory.congr_hom he z)⟩

theorem rejoins (h : ∀ (U : Opens (Schemes.Point S)) (hx : x ∈ U),
    ∃ (V : Opens (Schemes.Point S)) (hv : x ∈ V) (j : V ≤ U)
      (g : A.space.tube V ⟶ A.space.bundle.fiber x),
      (Cycles.Transport.singular A.k).map (A.space.ins hv ≫ g) =
        (Cycles.Transport.singular A.k).map (𝟙 _) ∧
      (Cycles.Transport.singular A.k).map (g ≫ A.space.ins hx) =
        (Cycles.Transport.singular A.k).map (A.space.enlarge j)) : Rejoins A x := by
  intro U hx
  obtain ⟨V,hv,j,g,he,hh⟩ := h U hx
  let e := A.space.iso x
  refine ⟨V,hv,homOfLE j,(contra A.k).map (g ≫ e.inv).op,?_,?_⟩
  · change (contra A.k).map (g ≫ e.inv).op ≫ (contra A.k).map (e.hom ≫ A.space.ins hv).op = 𝟙 ((contra A.k).obj (op (A.space.pair x)))
    rw [← Functor.map_comp,← op_comp,Category.assoc,← Category.assoc (A.space.ins hv),op_comp,op_comp,
      Functor.map_comp,Functor.map_comp,concord he,op_id,CategoryTheory.Functor.map_id,Category.comp_id,
      ← Functor.map_comp,← op_comp,Iso.hom_inv_id,op_id,CategoryTheory.Functor.map_id]
  change (contra A.k).map (e.hom ≫ A.space.ins hx).op ≫ (contra A.k).map (g ≫ e.inv).op = (contra A.k).map (A.space.enlarge j).op
  rw [← Functor.map_comp,← op_comp,Category.assoc,Iso.inv_hom_id_assoc,concord hh]

end SharpPeriods.RelativeBetti.BaseChange
