module

public import PeriodAlgebraicBundleCut.Open

@[expose] public section

/-! # Specialization of a relative basis at every complex point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleSheet
open scoped AffineRings
variable (S : Rings K G) (u : Pt K) (k : ℕ) {r : ℕ} (v : Fin r → S.H k)

structure Specialization where
  T : Rings ℂ G
  [smooth : ∀ i,Algebra.Smooth ℂ (T.abs.R i)]
  map : Morphism u S T.abs
  cartesian : map.Cartesian
  basis : Basis T.abs k (map.coho k ∘ v)
attribute [instance] Specialization.smooth

theorem principal_point [∀ i,Algebra.Smooth K (S.R i)] (hy : SpecializationEtale.Principal u)
    (hv : Basis S k v) : Nonempty (Specialization S u k v) := by
  let _ := u.toRingHom.toAlgebra
  have : IsScalarTower ℂ K ℂ := .of_algebraMap_eq fun x => (u.commutes x).symm
  obtain ⟨a,ha⟩ := hy
  let T := tensor ℂ S
  have : ∀ i,Algebra.Smooth ℂ (T.abs.R i) := fun i => smooth ℂ S i
  let f : Morphism u S T.abs := incl ℂ S
  exact ⟨⟨T,f,cartesian ℂ S,(Open.degree ℂ S a k).frame hv⟩⟩

theorem sequence {n : ℕ} (h : SpecializationEtale.Sequence u n) [∀ i,Algebra.Smooth K (S.R i)]
    (hf : Free S) (hv : Basis S k v) : Nonempty (Specialization S u k v) := by
  induction h with
  | principal u e => exact principal_point _ _ _ _ e hv
  | slice a _ _ hg y _ ih =>
    let f := slice S a
    have : ∀ i,Algebra.Smooth (cut a) ((after S a).R i) := smooth _ S
    obtain ⟨t⟩ := ih (after S a) (f.coho k ∘ v) (Slice.free S hg hf) (Slice.basis S hg hf hv)
    have e : (f.comp t.map).coho k ∘ v = t.map.coho k ∘ (f.coho k ∘ v) :=
      funext fun _ => f.homology t.map k _
    exact ⟨⟨t.T,f.comp t.map,(cartesian _ S).comp t.cartesian,e.symm ▸ t.basis⟩⟩

theorem specialize [Algebra.Smooth ℂ K] [∀ i,Algebra.Smooth K (S.R i)]
    {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (hf : Free S) (hv : Basis S k v) :
    Nonempty (Specialization S u k v) := by
  have h := coordinates D
  let t := SpecializationEtale.Frame.ofDual D.x D.component (by intro i j;convert h.dual i j) h.span
  exact sequence S u k v (SpecializationEtale.sequence (k := ℂ) t u) hf hv

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Fiber coordinates from integration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleSheet
open scoped AffineRings
variable {S : Rings K G} {u : Pt K} {k r : ℕ} {v : Fin r → S.H k}
theorem dot {V : Type} [AddCommGroup V] [Module ℂ V] (p : V →ₗ[ℂ] (Fin r → ℂ))
    (f : (Fin r → ℂ) →ₗ[ℂ] (V →ₗ[ℂ] ℂ)) (h : ∀ i x,f (Pi.single i 1) x = p x i)
    (g : Bijective f) : Bijective p := by
  let d := dotProductEquiv ℂ (Fin r)
  have e : p.dualMap.comp d.toLinearMap = f := by
    apply (Pi.basisFun ℂ (Fin r)).ext
    intro i
    rw [Pi.basisFun_apply]
    apply LinearMap.ext;intro x
    change dotProduct (Pi.single i 1) (p x) = f (Pi.single i 1) x
    rw [h];simp
  apply LinearMap.dualMap_bijective_iff.mp
  have hh : ⇑p.dualMap = ⇑f ∘ ⇑d.symm := funext fun x =>
    (congrArg p.dualMap (d.apply_symm_apply x)).symm.trans (DFunLike.congr_fun e (d.symm x))
  rw [hh];exact g.comp d.symm.bijective

namespace Specialization
variable (t : Specialization S u k v)
abbrev B := t.T.abs
def presentation : t.T.Presentation := fun i => AffineRings.affine (t.B.R i)
abbrev order : (t.T.space.Betti k) ≃ₗ[ℂ] (S.bundle.fiber u).Betti k :=
  LinearEquiv.ofBijective (t.map.place.betti k) ((t.cartesian.place).betti k)
def pairing : S.H k →ₗ[ℂ] Evaluation.Dual (S.bundle.fiber u) k :=
  t.order.symm.toLinearMap.dualMap.comp ((t.T.pair t.presentation k).comp (t.map.coho k))
def row : (S.bundle.fiber u).Betti k →ₗ[ℂ] (Fin r → ℂ) := LinearMap.pi (fun i => t.pairing (v i))
theorem bijective : Bijective t.row := by
  let b := combo (restricted t.B k) (t.map.coho k ∘ v)
  let f := t.order.symm.toLinearMap.dualMap.comp ((t.T.pair t.presentation k).comp b)
  refine dot t.row f ?_ ?_
  · intro i x
    change t.T.pair _ _ (combo _ _ (Pi.single i 1)) (t.order.symm x) = _
    rw [combo_single];rfl
  exact (LinearMap.dualMap_bijective_iff.mpr t.order.symm.bijective).comp
    ((t.T.perfect t.presentation k).comp t.basis)
def coordinates := LinearEquiv.ofBijective t.row t.bijective
theorem scales (b x) : t.pairing (restricted S k b x) = u b • t.pairing x := by
  unfold pairing
  rw [LinearMap.comp_apply,LinearMap.comp_apply,t.map.graded,
    show restricted t.B k (u b) (t.map.coho k x) = u b • t.map.coho k x from
      DFunLike.congr_fun ((restricted t.B k).commutes (u b)) _, map_smul,map_smul];rfl
end Specialization

end SharpPeriods.AlgebraicBundleCut


end

/-! ## Principal freeness in each cohomological degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleCut

open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleRelative AlgebraicBundleDiagram
variable {K L M : Type} [CommRing K] [Algebra ℂ K] [CommRing L] [Algebra ℂ L] [CommRing M] [Algebra ℂ M]
  {G : Diagram.Shape}
open AlgebraicBundleBase AlgebraicBundleGrowth AlgebraicBundleNode
variable [IsDomain K] [Algebra.Smooth ℂ K] (S : Rings K G) [∀ i,Algebra.Smooth K (S.R i)]
  {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n))
include D

theorem supported : ∃ (a : K) (r : ℕ) (v : Fin r → S.rel.H),a ≠ 0 ∧ Open.Supports (action S) v a := by
  let F := S.family D (S.smooth D)
  obtain ⟨t⟩ := F.framed (S.regular D _)
  refine ⟨t.p,t.rank,t.v,t.nz,?_,t.support⟩
  apply LinearMap.ker_eq_bot.mp
  exact LinearMap.ker_eq_bot'.mpr fun x hx => funext (t.independent x hx)

theorem degree (k : ℕ) : ∃ (a : K) (r : ℕ) (v : Fin r → S.H k),a ≠ 0 ∧ Open.Supports (restricted S k) v a := by
  let F := S.family D (S.smooth D)
  let W := (S.respects D (S.smooth D)).operators k
  have h : W.Holonomic := (S.respects D _).regular k (S.regular D _) |>.holonomic
  let _ := baseModule S k
  have : IsScalarTower ℂ K (S.H k) := IsScalarTower.of_algebraMap_smul fun c x =>
    DFunLike.congr_fun ((restricted S k).commutes c) x
  have hx (i) : W.x i = Polynomials.mult ℂ (D.x i) := rfl
  have hd : SpecializationFree.Leibniz K (fun i => (W.d i).toAddMonoidHom) :=
    fun i a v => ⟨diff D i a,Subtype.ext (F.leibniz i a v.val)⟩
  have e : ∃ a : K,a ≠ 0 ∧ SpecializationFree.BasisOn a (S.H k) := by
    refine SpecializationFree.generic_basis hd (AlgebraicBundleLine.Basis.generated W D.x hx h) ?_
    obtain ⟨V,m,hv,ha,hc⟩ := h
    have ht (i) : V.Steps 1 (Polynomials.mult ℂ (D.x i)) := by rw [← hx];exact ha (.inl i)
    exact ⟨_,fun _ _ e => Generic.rank_bound _ (independent D) ht e hv hc⟩
  obtain ⟨p,hp,r,v,hv,hs⟩ := e
  refine ⟨p,r,v,hp,?_,fun x => ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    exact LinearMap.ker_eq_bot'.mpr fun x hx => funext (Fintype.linearIndependent_iff.mp hv x hx)
  obtain ⟨j,hj⟩ := hs x
  obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hj
  exact ⟨j,a,ha.symm⟩

theorem generic (k : ℕ) : ∃ (a : K) (r : ℕ) (v : Fin r → S.H k),a ≠ 0 ∧ ∀ b,a ∣ b →
    let L := _root_.Localization.Away b
    Free (tensor L S) ∧ Basis (tensor L S) k ((incl L S).coho k ∘ v) := by
  obtain ⟨a,m,w,ha,hw⟩ := supported S D
  obtain ⟨p,r,v,hp,hv⟩ := degree S D k
  refine ⟨a*p,r,v,mul_ne_zero ha hp,fun b h => ?_⟩
  let L := _root_.Localization.Away b
  have h1 : IsUnit (algebraMap K L a) := IsLocalization.Away.isUnit_of_dvd b ((dvd_mul_right a p).trans h)
  have h2 : IsUnit (algebraMap K L p) := IsLocalization.Away.isUnit_of_dvd b ((dvd_mul_left p a).trans h)
  exact ⟨⟨m,_,(Open.extend L S b).basis hw h1⟩,(Open.degree L S b k).basis hv h2⟩

end SharpPeriods.AlgebraicBundleCut
