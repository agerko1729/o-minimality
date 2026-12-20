module

public import PeriodRelativeBettiDegrees.Image
public import PeriodRelativeBettiSingle
public import PeriodRelativeBettiTravel

@[expose] public section

/-!
# Uniform vanishing for finite diagrams of affine fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Degrees

open scoped BigOperators

open CategoryTheory Set AlgebraicGeometry Schemes Cycles.Chains
open scoped Schemes AffineRings

variable {G : Diagram.Shape} (D : Diagram.System G) (hc : D.Cancel) {k : ℕ}
  (h : ∀ j n, n + G.level j = k → Subsingleton (Cycles.Chains.H (∅ : Set (D.X j)) n))

include h in
private theorem reduction : D.Reduction k (fun _ _ x => x = 0) := by
  intro n _ x hx hp j
  by_cases he : n + G.level j = k
  swap
  · exact ⟨0,by rw [hx.1 n j he,map_zero,sub_zero]⟩
  have hz : IsCycle (∅ : Set (D.X j)) n (x n j) := by
    cases n with
    | zero => trivial
    | succ n =>
      have hw : x n = 0 := funext fun l => hp n (by omega) l
      have hm : D.diff x n j = 0 := by rw [show D.diff x = 0 from hx.2];rfl
      rw [D.diff_apply,hw,map_zero,add_zero,D.vert_apply] at hm
      have hd := congrArg (G.sign j • ·) hm
      rw [smul_smul,G.sign_sq,one_smul,smul_zero] at hd
      change boundary _ _ _ ∈ _
      rw [hd]
      exact Submodule.zero_mem _
  let _ := h j n he
  obtain ⟨v,hv⟩ := hz.represents
  rw [Subsingleton.elim v 0] at hv
  obtain ⟨b,hb⟩ := (residue_eq_zero_iff _).mp (hv.trans (map_zero _))
  exact ⟨b,Hyperdescent.Single.support_empty _ hb⟩

include hc h in
theorem total : Subsingleton (D.H k) := by
  have hz (v : D.H k) : v = D.project k 0 := by
    obtain ⟨x,rfl⟩ := D.project_surjective k v
    obtain ⟨y,_,he,hy⟩ := D.normalize hc (T := fun _ _ x => x = 0) (fun _ _ => rfl) (reduction D h) x.2
    rw [show y = 0 from funext fun n => funext (hy n)] at he
    exact (D.class_eq k).mpr he
  exact ⟨fun u v => (hz u).trans (hz v).symm⟩

variable (K R : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
  [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [Algebra K R] [IsScalarTower ℂ K R]

open Hyperdescent
attribute [local instance] Pair.Layout.baseFinite

theorem affine_bound : ∃ b : ℕ, ∀ x n, b ≤ n →
    Subsingleton (Cycles.Chains.H (∅ : Set (Single.space K R x)) n) := by
  obtain ⟨b,hb⟩ := bound (Single.proj K R) (Single.mark R)
  refine ⟨b,fun x n hn => ?_⟩
  let _ := hb (specMap x) n hn
  exact ((Single.resolves (Single.system K R x) n).classes.symm.trans (Single.classes K R n x)).injective.subsingleton

variable {K} (A : AlgebraicBundleDiagram.Rings K G) [∀ i, Algebra.FiniteType ℂ (A.R i)]

theorem diagram : ∃ b : ℕ, ∀ x n, b ≤ n → Subsingleton ((A.bundle.fiber x).H n) := by
  let P := fun j k => ∀ x n, n + G.level j = k → Subsingleton (Cycles.Chains.H (∅ : Set ((A.bundle.fiber x).X j)) n)
  obtain ⟨b,hb⟩ := finite_bound P fun j => by
    obtain ⟨m,hm⟩ := affine_bound K (A.R j)
    exact ⟨m+G.level j,fun k hk x n hn => hm x n (by omega)⟩
  refine ⟨b,fun x n hn => total _ ?_ (fun j => hb j n hn x)⟩
  let m : (A.bundle.fiber x).Morphism A.space := ⟨fun j => incl (A.locus j x),fun _ _ _ => rfl⟩
  exact A.square.transfer (m.coarsens (fun _ => Subtype.val_injective))

end SharpPeriods.RelativeBetti.Degrees
