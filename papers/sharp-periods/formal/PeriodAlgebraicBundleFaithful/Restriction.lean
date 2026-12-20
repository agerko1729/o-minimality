module

public import PeriodAlgebraicBundleCoherent

@[expose] public section

/-! # Smooth cuts with one invertible partial derivative -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleFaithful
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open AlgebraicBundleCoherent AlgebraicBundleCut
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
namespace Face
open AlgebraicBundleResidue.Coordinates SpecializationEtale
variable {n : ℕ} (D : Coframe.Coordinates ℂ K (Fin n)) (i : Fin n) (g : K)
theorem replace : (matrix D (Function.update D.x i g)).det = D.component i g := by
  let c := fun j => D.component j g
  let M : Matrix (Fin n) (Fin n) K := 1
  have he : ∑j,c j • M j = c := by
    funext l
    simp [M,Matrix.one_apply,Pi.smul_apply,Finset.sum_apply]
  have hm : matrix D (Function.update D.x i g) = M.updateRow i c := by
    ext j l
    by_cases e : j=i
    · subst j; simp only [AlgebraicBundleResidue.Coordinates.matrix,Function.update_self,Matrix.updateRow_self]; rfl
    · simp [AlgebraicBundleResidue.Coordinates.matrix,Function.update_of_ne e,Matrix.updateRow_ne e,M,Matrix.one_apply,D.dual,eq_comm]
  rw [hm,← he,Matrix.det_updateRow_sum]
  simp [c,M]
def frame : SpecializationEtale.Frame ℂ K (Fin n) :=
  let h := AffineArithmetic.coordinates D
  SpecializationEtale.Frame.ofDual D.x D.component (by intro i j;convert h.dual i j) h.span
def coframe (F : SpecializationEtale.Frame ℂ K (Fin n)) : Coframe.Coordinates ℂ K (Fin n) :=
  AffineArithmetic.coframe (⟨by intro i j;convert F.acts i j,F.span⟩ : Variation.Coordinates F.u F.dual)
def reorder (F : SpecializationEtale.Frame ℂ K (Fin n)) (p : Equiv.Perm (Fin n)) :
    SpecializationEtale.Frame ℂ K (Fin n) where
  u := F.u ∘ p.symm
  basis := F.basis.reindex p
  exact' i := by rw [Module.Basis.reindex_apply,F.exact'];rfl
variable [Algebra.Smooth ℂ K]
theorem good (h : IsUnit (D.component i g)) :
    g ∈ nonZeroDivisors K ∧ Algebra.Smooth ℂ (cut g) ∧ Nonempty (Coframe.Coordinates ℂ (cut g) (Fin (n-1))) := by
  have : IsNoetherianRing K := Algebra.FiniteType.isNoetherianRing ℂ K
  cases n with
  | zero => exact i.elim0
  | succ m =>
    let B := AlgebraicBundleResidue.Coordinates.change D (Function.update D.x i g) (by
      have e : IsUnit (AlgebraicBundleResidue.Coordinates.matrix D (Function.update D.x i g)).det := by rw [replace D i g];exact h
      convert e)
    let T := reorder (frame B) (Equiv.swap i 0)
    have he : T.equation 0 = g := by
      change Function.update D.x i g ((Equiv.swap i 0).symm 0) - algebraMap ℂ K 0 = g
      simp
    rw [← he]
    exact ⟨cartier _ _ (T.normal 0),cut_smooth _ (T.normal 0),⟨coframe (T.face 0)⟩⟩
end Face
end SharpPeriods.AlgebraicBundleFaithful


end

/-! ## Torsion in one degree is detected by base change in the preceding degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleFaithful
open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleTransport AlgebraicBundleOrigin
open AlgebraicBundleBase AlgebraicBundleApproach
open AlgebraicGeometry CategoryTheory
open scoped Topology AffineRings Schemes AlgebraicGeometry AffineArithmetic
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (S : Rings K G)
    (E : S.Presentation) {k r : ℕ}
open AlgebraicBundle

open AlgebraicBundleCoherent AlgebraicBundleCut
open Schemes (Away localize)
open AlgebraicBundleRealization.Coordinates (old)
attribute [local instance] smooth_away AlgebraicBundleBase.smooth
namespace Chase
open AlgebraicBundleLine AlgebraicBundleGM
variable {C D E : AlgebraicBundleGM.System} {P : Grade C} {Q : Grade D} {T : Grade E}
    {p : Map C D} {q : Map D E} (hp : P.Preserves Q p) (hq : Q.Preserves T q)
    (i : Injective p.f) (s : Surjective q.f) (e : p.f.range = q.f.ker)
include i s e in
theorem zero (k : ℕ) (h : ∀ j,j+1=k → Surjective (hq.map j)) {x : P.H k}
    (hx : hp.map k x = 0) : x=0 := by
  obtain ⟨v,hv⟩ := C.onto x.val
  have u : D.cls (p.z v)=0 := by rw [← p.cls,hv];exact congrArg Subtype.val hx
  obtain ⟨y,hy⟩ := (D.exact _).mp u
  change D.d y=p.f v.val at hy
  apply Subtype.ext
  change x.val=0
  rw [← (P.mem k _).mp x.prop,← hv,P.cls]
  cases k with
  | zero =>
    have eq : P.z 0 v = 0 := Subtype.ext (i (by
      change p.f (P.part 0 v.val) = p.f 0
      rw [← hp,← hy,Q.zero,map_zero]))
    rw [eq,map_zero]
  | succ j =>
    let a := Q.part j y
    have ha : D.d a=p.f (P.part (j+1) v.val) := by rw [show a=Q.part j y from rfl,Q.succ,hy,hp]
    let z : E.Z := ⟨q.f a,by change E.d (q.f a)=0;rw [q.chain,ha];exact e.le ⟨_,rfl⟩⟩
    have hz : T.z j z=z := by
      apply Subtype.ext
      change T.part j (q.f (Q.part j y)) = _
      rw [hq,Q.idem]
    obtain ⟨c,hc⟩ := h j rfl (T.at' j (E.cls z))
    obtain ⟨b,hb⟩ := D.onto c.val
    have ht : E.cls z=E.cls (q.z b) := by
      have he : q.h c.val = T.mark j (E.cls z) := congrArg Subtype.val hc
      rw [← hb,q.cls,T.cls,hz] at he
      exact he.symm
    obtain ⟨t,ht⟩ := (E.equality z (q.z b)).mp ht
    obtain ⟨w,rfl⟩ := s t
    change E.d (q.f w)=q.f a-q.f b.val at ht
    have hv : a-b.val-D.d w ∈ q.f.ker := by
      change q.f (a-b.val-D.d w)=0
      rw [map_sub,map_sub,← q.chain,ht,sub_self]
    obtain ⟨v',hv'⟩ := e.ge hv
    apply (C.exact _).mpr
    refine ⟨v',i ?_⟩
    change p.f (C.d v') = p.f (P.part (j+1) v.val)
    rw [← p.chain,hv',map_sub,map_sub,D.square,show D.d b.val=0 from b.prop,sub_zero,sub_zero,ha]
end Chase
variable [∀i,Algebra.Smooth K (S.R i)] {g : K}
theorem no_torsion (hg : g ∈ nonZeroDivisors K)
    (h : ∀ j,j+1=k → Surjective ((slice S g).coho j)) {w : S.H k}
    (hw : restricted S k g w = 0) : w=0 :=
  Chase.zero (homogeneous S g) (slice S g).grade (Slice.left_inj S hg)
    (Slice.onto S g) (Slice.exact S g) k h hw
end SharpPeriods.AlgebraicBundleFaithful
