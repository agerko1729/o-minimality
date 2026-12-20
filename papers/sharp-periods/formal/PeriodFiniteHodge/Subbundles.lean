module

public import PeriodMixedStrictness

@[expose] public section

/-!
# The zero and full algebraic subbundles on an arbitrary smooth stratum
-/

noncomputable section

open Set Function Module
open scoped Classical ComplexOrder

namespace SharpPeriods.FiniteHodge

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle HodgeBundles Hodge.Decomposition
open scoped Schemes AlgebraicGeometry
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D : Image P)

abbrev zero (S : Schemes.Space) : S.left.Modules := SheafOfModules.free (Fin 0)

instance (S : Schemes.Space) : SheafOfModules.IsFiniteType (zero S) := by
  let G := SheafOfModules.free.generatingSections (R := S.left.ringCatSheaf) (Fin 0)
  exact ⟨⟨G.localGeneratorsData,⟨fun _ => ⟨inferInstanceAs (Finite (Fin 0))⟩⟩⟩⟩

theorem id_zero (S : Schemes.Space) : 𝟙 (zero S) = 0 := by
  apply (SheafOfModules.freeHomEquiv (zero S) (I := Fin 0)).injective
  exact funext fun i => Fin.elim0 i

omit [Smooth S.hom] in
theorem sections_zero (U : S.left.Opens) (a : Γ(zero S,U)) : a = 0 := by
  exact congrArg (fun f => Map.app f U a) (id_zero S)

omit [Smooth S.hom] in
theorem stalk_zero (x : S.left) (a : Stalk.space (zero S) x) : a = 0 := by
  obtain ⟨U,_,h,b,rfl⟩ := Stalk.representative (zero S) x (show x ∈ (⊤ : S.left.Opens) from trivial) a
  rw [sections_zero U b,map_zero]

def empty : Part D.M where
  N := zero S
  i := 0
  mono := ⟨by
    intro Z g h _
    rw [← Category.comp_id g,← Category.comp_id h,id_zero,Limits.comp_zero,Limits.comp_zero]⟩
  split x := ⟨0,fun a => (stalk_zero x a).symm⟩

def whole : Part D.M where
  N := D.M
  i := 𝟙 _
  split x := ⟨_,MixedComparison.stalk_inv (Iso.refl _) x⟩

theorem empty_sections (U : Op S) : (empty D).sections U = ⊥ := by
  refine bot_unique fun a ⟨b,e⟩ => ?_
  rw [← e,show b = (0 : Γ((empty D).N,U.val)) from sections_zero U.val b,map_zero]
  exact Submodule.zero_mem _

theorem whole_sections (U : Op S) : (whole D).sections U = ⊤ := top_unique fun a _ => ⟨a,rfl⟩

theorem empty_space (x : Schemes.Point S) : (empty D).space D.identify x = ⊥ := by
  refine bot_unique fun a ha => ?_
  obtain ⟨C,hc,⟨B⟩⟩ := Flat.joint D.M (empty D).N x
  obtain ⟨v,hv,rfl⟩ := MixedStrictness.sections D x C.U hc _ B a ha
  rw [empty_sections,Submodule.mem_bot] at hv
  rw [hv,map_zero]
  exact Submodule.zero_mem _

theorem whole_space (x : Schemes.Point S) : (whole D).space D.identify x = ⊤ := by
  refine top_unique fun a _ => ⟨D.identify.toDR x a,?_⟩
  change (D.identify.toDR x).symm (Map.fiber (𝟙 _) x (D.identify.toDR x a)) = a
  refine (congrArg (D.identify.toDR x).symm ?_).trans ((D.identify.toDR x).symm_apply_apply a)
  refine LinearMap.ext fun b => congrArg (D.identify.toDR x a) (LinearMap.ext fun u => congrArg b ?_)
  obtain ⟨U,h,v,rfl⟩ := D.M.presheaf.exists_germ_eq u
  exact Map.germ _ _ h v

end SharpPeriods.FiniteHodge
