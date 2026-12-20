module

public import PeriodGeometricEvaluation.Chain

@[expose] public section

/-!
# Intrinsic pairing on the categorical fiber and the base-changed de Rham form
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology

namespace SharpPeriods.GeometricEvaluation

open AlgSphere.Single AlgebraicBundleSheet DeRham Hartshorne
open Cycles Cycles.Chains
open scoped Schemes AffineRings

variable {K R A : Type} [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R] [CommRing A] [Algebra ℂ A]
  (S : Emb K) (E : Emb R) (F : Emb A) (x : Pt K)
  (g : R →ₐ[ℂ] A) (eq : ∀ b, g (algebraMap K R b) = algebraMap ℂ A (x b))
  {k : ℕ}

variable (U : Schemes.Regions (fullCover R) (Schemes.cut (⊤ : Ideal R)))

abbrev mapSlot :=
  (((atlas U K S E).realize.fiber (mem_univ (S.store x))).map main).comp (project S E x g eq)

theorem chart_value (y : Pt A) :
    (mapSlot S E x g eq U y).val = Schemes.specMap (y.comp g) := by
  change (atlas U K S E).chart main _ = _
  exact (atlas_at U K S E _ _).trans (congrArg Schemes.specMap (reading S E x g eq y))

variable [Algebra.FiniteType K R] [Algebra.FormallySmooth K R] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (ω : Omega K R k) (hω : d K R k ω = 0)
  (z : Chain (Pt A) k) (hc : Cycle z) (hz : z ∈ supports (tame (AlgebraicBundleSheet.frame F).map k))
  (s : Schemes.Point (Schemes.affine K)) (hs : Schemes.atSlot s S = S.store x)
  (b : Schemes.betti (projection K) (Schemes.cut (⊤ : Ideal R)) s k)

include hc hz in
theorem period
    (hb : Represents _ k (mapping (mapSlot S E x g eq U) k z)
      (Schemes.sendClass S (projection K) _ k s hs b)) :
    U.period (projection K) (actual U K S) (identify U K k (ofForm ω hω)) s b =
      moment F ((lift x g eq).pull k ω) z := by
  let v : (absolute K R).cochains.cycles k := ⟨_,concrete_closed _ hω⟩
  obtain ⟨w,hw⟩ := (absolute K R).cochains.representatives (concrete ω)
  let p := mapped S E x g eq z
  have hp := mapped_closed S E x g eq z hc
  let q : ((layout S E).bundle.fiber (S.store x)).cycles k :=
    ⟨AlgSphere.Column.one _ 0 p,AlgSphere.Column.cycle _ _ _ hp⟩
  have hq : (layout S E).coords.Tame (S.store x) q.val :=
    AlgSphere.Column.tame _ _ _ _ (mapped_tame S E F x g eq z hz)
  let T := atlas U K S E
  have hi := T.integrates (ofForm ω hω) (mem_univ (S.store x)) v rfl w hw q hq
  have he := U.send_value (projection K) (actual U K S) (identify U K k (ofForm ω hω)) hs b
  have ha := pairing U K S E (ofForm ω hω)
  have hd {X : Type} [TopologicalSpace X] {m : ℕ} {L M : Cycles.Pairing m X}
      (h : L = M) (t : SharpLN.LN.RealSpace m) : HEq (L.value t) (M.value t) := by cases h; rfl
  refine he.symm.trans ((DFunLike.congr_fun (eq_of_heq (hd ha _)) _).trans ?_)
  unfold mapSlot at hb
  rw [mapping_comp] at hb
  have ht := AlgSphere.Column.project (S.store x) 0 p T.realize (mem_univ _) hp hb
  refine (congrArg ((T.pairing (ofForm ω hω)).value (S.store x)) ht.symm).trans ?_
  exact hi.trans ((AlgSphere.Column.evaluates _ 0 p _).trans (read_chain S E F x g eq z hz ω hw))

end SharpPeriods.GeometricEvaluation
