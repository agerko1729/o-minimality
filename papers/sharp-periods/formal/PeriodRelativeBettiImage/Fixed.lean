module

public import PeriodRelativeBettiImage.Quasi
public import PeriodRelativeBettiImage.Adapted

@[expose] public section

/-!
# A relative contraction acts as the identity on singular cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace Cycles.Transport unitInterval HomologicalComplex

variable {X : TopCat.{0}} {Z : Set X} {U : Opens X} (x : U) (K : Adapted Z x.val U)

abbrev openChains (Z : Set X) (U : Opens X) := cochains ℂ (atOpen Z U)

def fixed : atOpen Z U ⟶ atOpen Z U :=
  ofMap (.const _ x) (fun z hz => show x.val ∈ Z from K.start z ▸ K.relative 0 z hz)

def path : C(I × ↥U,↥U) :=
  ⟨fun z => ⟨K.path z,K.within z.1 z.2⟩,K.path.continuous.subtype_mk _⟩

theorem preserves (j : ℕ) : (singular j).map (fixed x K) = 𝟙 _ :=
  (relative_homotopy j (path x K) K.relative (fixed x K) (𝟙 _)
    (fun z => Subtype.ext (K.start z)) (fun z => Subtype.ext (K.finish z))).trans ((singular j).map_id _)

def fixedMap : openChains Z U ⟶ openChains Z U := (cochainFunctor ℂ).map (fixed x K).op

theorem fixedHomology (j : ℕ) : homologyMap (fixedMap x K) j = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun v => (identify (atOpen Z U) j).injective ?_
  change identify _ _ (homologyMap ((cochainFunctor ℂ).map (fixed x K).op) j v) = identify _ _ v
  rw [identify_natural]
  unfold pull
  rw [preserves]
  rfl

theorem fixed_exact {L : CochainComplex Mod ℕ} (f : L ⟶ L) (j : ℕ)
    (he : homologyMap f j = 𝟙 _) (v : L.X j) (hv : L.d j (j+1) v = 0) :
    v - f.f j v ∈ (L.d (sh.prev j) j).hom.range := by
  let S := L.sc j
  let g := (shortComplexFunctor Mod sh j).map f
  have hh : v ∈ Kronecker.Closed S := by
    change L.d j (sh.next j) v = 0
    rwa [show sh.next j = j+1 from sh.next_eq' rfl]
  let a : Kronecker.Closed S := ⟨v,hh⟩
  have h : Kronecker.cls S (a - Kronecker.mapped g a) = 0 := by
    rw [map_sub,← Kronecker.class_map]
    change ShortComplex.homologyMap g = 𝟙 _ at he
    rw [he]
    exact sub_self _
  exact (Kronecker.cls_zero S _).mp h

end SharpPeriods.RelativeBetti.Image
