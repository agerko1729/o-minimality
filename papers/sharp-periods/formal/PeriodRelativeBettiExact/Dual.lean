module

public import PeriodRelativeBetti.Universal
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

@[expose] public section

/-!
# Short exact complexes of singular cochains over an arbitrary coefficient ring
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
variable (K : Type) [CommRing K]

abbrev Mod := ModuleCat.{0} K
abbrev Chains := ChainComplex (Mod K) ℕ
abbrev Cochains := CochainComplex (Mod K) ℕ

def dual : (Mod K)ᵒᵖ ⥤ Mod K where
  obj A := Kronecker.D A.unop
  map f := Kronecker.transpose f.unop
  map_id _ := by ext t x; rfl
  map_comp _ _ := by ext t x; rfl

instance : (dual K).Additive := ⟨by
  intro X Y f g
  ext t
  exact LinearMap.ext fun x => (show Module.Dual K X.unop from t).map_add (f.unop x) (g.unop x)⟩

instance : (Kronecker.cochainFunctor (R := K)).Additive := ⟨by
  intro X Y f g
  ext n t
  exact LinearMap.ext fun x => (show Module.Dual K (X.unop.X n) from t).map_add (f.unop.f n x) (g.unop.f n x)⟩

variable {K} (A : ShortComplex (Chains K))

def flip : ShortComplex (Cochains K) := A.op.map Kronecker.cochainFunctor

theorem exact_flip (h : A.ShortExact) (hP : ∀ n, Projective (A.X₃.X n)) : (flip A).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  let S := A.map (HomologicalComplex.eval _ _ n)
  have hs : S.ShortExact := (shortExact_iff_degreewise_shortExact _).mp h n
  let _ : Projective S.X₃ := hP n
  exact ((hs.splittingOfProjective.op).map (dual K)).shortExact

theorem start {C : Type*} [Category C] [Abelian C] (A : ShortComplex (CochainComplex C ℕ))
    (h : A.ShortExact) : Mono (homologyMap A.f 0) := by
  let _ : Mono (A.f.f 0) := ((shortExact_iff_degreewise_shortExact _).mp h 0).mono_f
  exact mono_homologyMap_of_mono_of_not_rel A.f 0 (fun i hi => by change i+1 = 0 at hi; omega)

theorem exact_values {S : ShortComplex (Mod K)} (h : S.Exact) : Function.Exact S.f.hom S.g.hom :=
  fun x => ⟨(S.moduleCat_exact_iff.mp h) x,fun ⟨v,hv⟩ => hv ▸ ConcreteCategory.congr_hom S.zero v⟩

end SharpPeriods.RelativeBetti.LongExact
