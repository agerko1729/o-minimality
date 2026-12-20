module

public import PeriodAlgebraicBundleBase.Points
public import PeriodDiagramHomology.Continuations

@[expose] public section

/-!
# Cartesian change of coefficient rings preserves endpoint transport
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgebraicBundleBase

open scoped BigOperators

open Set Function AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings

variable {G : Diagram.Shape} {A B : Diagram.System G} {m : A.Morphism B}

theorem Invertible.classes (h : Invertible m) (k : ℕ) : Bijective (m.classes k) := by
  have he : m.classes k = (B.identify k).symm ∘ m.betti k ∘ A.identify k := by
    funext u
    exact ((B.identify k).eq_symm_apply).mpr (m.betti_apply k u).symm
  rw [he]
  exact (B.identify k).symm.bijective.comp ((h.betti k).comp (A.identify k).bijective)

namespace Morphism

variable {K L : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L]
  {p : K →ₐ[ℂ] L} {S : Rings K G} {U : Rings L G} (v : Morphism p S U)
  {T : Type} [TopologicalSpace T] (g : T → Pt L)

def family : (U.bundle.pull g (U.joint g)).Morphism (S.bundle.pull (pre p ∘ g) (S.joint _)) where
  map i := ⟨fun x => ⟨(x.1.1,v.point i x.1.2),(v.projection i _).trans (congrArg (pre p) x.2)⟩,
    (continuous_subtype_val.fst.prodMk ((v.point i).continuous.comp continuous_subtype_val.snd)).subtype_mk _⟩
  comm i j e := ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl (v.arrow i j e _).symm)

theorem inclusion (t : T) {a : Pt L} (ht : g t = a) :
    (v.family g).comp (U.bundle.includeAt g (U.joint _) t ht) =
      (S.bundle.includeAt (pre p ∘ g) (S.joint _) t (congrArg (pre p) ht)).comp (v.fiber a) := rfl

variable {v}

theorem Cartesian.family (h : v.Cartesian) (hg : Continuous g) : Invertible (v.family g) := by
  intro i
  let Z := S.bundle.space (pre p ∘ g) i
  let a : C(Z,Pt L) := ⟨fun z => g z.1.1,hg.comp continuous_subtype_val.fst⟩
  let b : C(Z,Pt (S.R i)) := ⟨fun z => z.1.2,continuous_subtype_val.snd⟩
  obtain ⟨f,hf,hv⟩ := h.joins i a b fun z => z.2
  let q : C(Z,U.bundle.space g i) := ⟨fun z => ⟨(z.val.1,f z),hf z⟩,
    (continuous_subtype_val.fst.prodMk f.continuous).subtype_mk _⟩
  refine ⟨q,fun x => Subtype.ext (Prod.ext rfl ?_),fun z => Subtype.ext (Prod.ext rfl (hv z))⟩
  exact h.unique _ _ _ ((hf _).trans x.2.symm) (hv _)

theorem Cartesian.travels (h : v.Cartesian) {x y : Pt L} (γ : Path x y) (k : ℕ)
    (c : (U.bundle.fiber x).H k) (d : (U.bundle.fiber y).H k) :
    U.bundle.Travels γ k c d ↔ S.bundle.Travels (γ.map (pre p).continuous) k
      ((v.fiber x).classes k c) ((v.fiber y).classes k d) := by
  let r := v.family γ
  let δ := γ.map (pre p).continuous
  have he (j : unitInterval) {t : Pt L} (hj : γ j = t) (z : (U.bundle.fiber t).H k) :
      r.classes k ((U.bundle.includeAt γ (U.joint _) j hj).classes k z) =
      (S.bundle.includeAt δ (S.joint _) j (congrArg (pre p) hj)).classes k ((v.fiber t).classes k z) := by
    rw [← Diagram.System.Morphism.classes_comp,← Diagram.System.Morphism.classes_comp]
    rfl
  constructor
  · rintro ⟨_,hh⟩
    exact ⟨S.joint _,(he 0 γ.source c).symm.trans ((congrArg (r.classes k) hh).trans (he 1 γ.target d))⟩
  rintro ⟨_,hh⟩
  exact ⟨U.joint _,((h.family γ γ.continuous).classes k).1 ((he 0 γ.source c).trans (hh.trans (he 1 γ.target d).symm))⟩

end Morphism

end SharpPeriods.AlgebraicBundleBase
