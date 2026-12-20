module

public import PeriodPureForms.Integration
public import PeriodAlgebraicBundlePeriod

@[expose] public section

/-! # Relative integration over a single complex base point -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCech

open AlgebraicBundleBase AlgebraicBundleDiagram AlgebraicBundleSheet PureForms
variable {G : Diagram.Shape} (S : Rings ℂ G)
abbrev idPoint := AlgHom.id ℂ ℂ

theorem absolute_eq : S.abs = S := by
  cases S
  rename_i R r a b h f e
  suffices q : a = b by subst b; rfl
  funext i
  apply Algebra.algebra_ext
  exact @IsScalarTower.algebraMap_apply ℂ ℂ (R i) _ _ _ _ (b i) (a i) (h i)

theorem identity_cartesian : (identity S).Cartesian := by
  constructor
  · exact fun _ _ _ _ h => h
  exact fun _ _ _ _ z h => ⟨z,h,fun _ => rfl⟩

theorem identity_coho (k : ℕ) (v : S.H k) : (identity S).coho k v = v := by
  apply Subtype.ext
  change (identity S).rel.h v.val = v.val
  obtain ⟨u,hu⟩ := S.rel.onto v.val
  rw [←hu]
  refine congrArg S.rel.cls (Subtype.ext ?_)
  funext i n
  change (identity S).rel.f u.val i n = u.val i n
  rw [Morphism.relative]
  exact @DeRham.pull_id ℂ _ _ _ (S.base i) n _

open AlgebraicBundlePeriod

/-- Integration over Spec ℂ is the ordinary absolute integration,
using the map which includes every complex point in the unique fiber. -/
theorem over_point (E : S.abs.Presentation) (k : ℕ) (v : S.abs.H k) (b : S.abs.space.Betti k) :
    period S.abs E idPoint k v ((identity S.abs).place.betti k b) = S.abs.pair E k v b := by
  have h := value S.abs E (T:=S.abs) E (identity S.abs) k v b
  exact h.trans (congrArg (fun w => S.abs.pair E k w b) (identity_coho S.abs k v))

theorem normalized (E : S.abs.Presentation) (k : ℕ) [∀i,Algebra.Smooth ℂ (S.abs.R i)] :
    Bijective (period S.abs E idPoint k) := by
  let f := (identity S.abs).place.betti k
  have e : f.dualMap.comp (period S.abs E idPoint k) = S.abs.pair E k :=
    LinearMap.ext fun v => LinearMap.ext (over_point S E k v)
  have b := LinearMap.dualMap_bijective_iff.mpr ((identity_cartesian S.abs).place.betti k)
  have t := S.abs.perfect E k
  rw [←e] at t
  exact ⟨fun _ _ h => t.1 (congrArg f.dualMap h),fun y => by
    obtain ⟨v,hv⟩ := t.2 (f.dualMap y)
    exact ⟨v,b.1 hv⟩⟩

theorem perfect (E : S.Presentation) (k : ℕ) [s : ∀i,Algebra.Smooth ℂ (S.R i)] :
    Bijective (period S E idPoint k) := by
  revert E s
  rw [←absolute_eq S]
  exact fun E h => @normalized _ S E k h

end SharpPeriods.PureCech
