module

public import PeriodRelativeBettiSubmersion.Bounds

@[expose] public section

/-!
# Local refinement by an affine source with compact lifting
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open SharpLN.LN Set Topology Filter
open scoped Classical
open Stokes.Description (Described)
open Hypercover (Lifts)

variable {X Y : TopCat.{0}} (R : Y → X → Prop) (A : Patch Y)

structure Refinement where
  dim : ℕ
  K : Set (RealSpace dim)
  closed : IsClosed K
  tame : Described (· ∈ K)
  f : C(K,X)
  p : C(K,A.region)
  natural : ∀ z, R (A.f (p z)) (f z)
  polynomial : ∃ g, Stokes.Description.Tuple g ∧ ∀ z, (p z).val = g z.val
  lifts : Lifts p

def Charted := ∀ y x, R (A.f y) x → ∃ B : Patch X, x ∈ range B.f ∧
  B.Graph (Subtype.val : A.region → _) (fun z => R (A.f z))

namespace Refinement

variable {R A} (T : Refinement R A) (r : ℝ)

abbrev cap := {t : RealSpace T.dim | t ∈ T.K ∧ ‖t‖ ≤ r}

instance : CompactSpace (T.cap r) := isCompact_iff_compactSpace.mp (by
  change IsCompact (T.K ∩ {t | ‖t‖ ≤ r})
  have he : {t : RealSpace T.dim | ‖t‖ ≤ r} = Metric.closedBall 0 r := by ext;simp
  rw [he]
  exact (isCompact_closedBall _ _).inter_left T.closed)

def put : C(T.cap r,T.K) := ⟨fun z => ⟨z.1,z.2.1⟩,continuous_subtype_val.subtype_mk _⟩

def identity {d : ℕ} {B : Set (RealSpace d)} (h : Described (· ∈ B)) : Patch B :=
  ⟨d,B,h,id,IsOpenEmbedding.id⟩

/-- Auxiliary vertices are in a compact set. Ordinary vertices can
be in different coordinate charts, even on a nonseparated source. -/
theorem localCover (c : Charted R A) (hr : 0 ≤ r) (U : Set Y) (hu : U ⊆ range A.f)
    (hp : A.Valid (· ∈ U)) (hs : ∀ t : A.region, A.f t ∈ U → ∃ k, T.p k = t ∧ ‖k.val‖ ≤ r) :
    (nerve (pre R U)).Exact := by
  let e := A.open'.isEmbedding.homeomorphOfSubsetRange hu
  let v : U → A.region := Subtype.val ∘ e.symm
  have hv (y : U) : A.f (v y) = y.val := congrArg Subtype.val (e.apply_symm_apply y)
  let q := Subtype.val ∘ v
  let P := A.sub hp
  have hP : P.Param q := by
    refine ⟨id,Stokes.Description.Poly.var,fun z => ?_⟩
    exact congrArg Subtype.val (A.open'.injective (show A.f (v (P.f z)) = A.f ⟨z.1,z.2.1⟩ from hv _))
  let K := TopCat.of (T.cap r)
  let S : (TopCat.of U) → K → Prop := fun y k => v y = T.p (T.put r k)
  let H : Patch K := identity (T.tame.both (capTame hr))
  have hH : H.Graph q S := by
    obtain ⟨g,hg,he⟩ := T.polynomial
    exact ⟨g,hg,fun y z => Subtype.ext_iff.trans (by rw [he];rfl)⟩
  have hc : ∀ y x, pre R U y x → ∃ B : Patch X, x ∈ range B.f ∧ B.Graph q (pre R U) := by
    intro y x hx
    obtain ⟨B,hb,g,hg,he⟩ := c (v y) x (by rw [hv]; exact hx)
    exact ⟨B,hb,g,hg,fun a z => by change R a.val _ ↔ _; rw [← hv a]; exact he _ _⟩
  refine compactNerve (pre R U) S (T.f.comp (T.put r)) ?_ ?_ ?_ fun n m z =>
    mixedDeforms _ S q P H hP hH Function.surjective_id hc n m z (A.mem_sub hp (hu z.1.1.2))
  · intro y k he
    change R y.val (T.f _)
    rw [← hv y,he]
    exact T.natural _
  · exact isClosed_eq ((continuous_subtype_val.comp e.symm.continuous).comp continuous_fst)
      ((T.p.continuous.comp (T.put r).continuous).comp continuous_snd)
  intro y
  obtain ⟨k,hk,he⟩ := hs (v y) ((hv y).symm ▸ y.property)
  exact ⟨⟨k.val,k.2,he⟩,hk.symm⟩

end Refinement

theorem affineCriterion (hc : ∀ y, ∃ A : Patch Y,
    y ∈ range A.f ∧ Charted R A ∧ Nonempty (Refinement R A)) : (nerve R).Exact := by
  apply localNerve
  intro W hW y hy
  obtain ⟨B,⟨t,rfl⟩,c,⟨T⟩⟩ := hc y
  obtain ⟨r,hr,hs⟩ := boundedLifts T.lifts ⟨fun k => ‖k.val‖,continuous_subtype_val.norm⟩ t
  obtain ⟨s,h₀,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hs ((hW.preimage B.open'.continuous).mem_nhds hy))
  let U := B.f '' Metric.ball t s
  have he (z) : B.f z ∈ U ↔ z ∈ Metric.ball t s := B.open'.injective.mem_set_image
  have hu : B.Valid (· ∈ U) := ⟨_,smallBall t.val h₀,he⟩
  exact ⟨U,B.open'.isOpenMap _ Metric.isOpen_ball,(he t).mpr (Metric.mem_ball_self h₀),
    image_subset_iff.mpr (fun _ h => (hb h).2),T.localCover r c hr.le U (image_subset_range _ _) hu
      (fun z hz => (hb ((he z).mp hz)).1)⟩

end SharpPeriods.Hyperdescent
