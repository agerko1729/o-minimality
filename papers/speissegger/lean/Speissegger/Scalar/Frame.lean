/- Copyright (c) 2026 Alex Gerko. Adapted from Hilbert16.Interior (SceneCover, SceneConstant)
   at b415e7ba0ec3fc30b65fb2a4bc1564c7a0f9f2b2 under 0BSD.
   This version allows arbitrary indices and fields with analytic representatives on tested patches. -/
module

public import Speissegger.Scalar.Basic
public import Hilbert16.Interior.SceneFrame
public import Hilbert16.Interior.SceneIdentity

@[expose] public section

/-! # Collecting a fixed analytic terminal over a tested scalar chart -/

noncomputable section
open Set Filter
open scoped Topology
open Hilbert16 Hilbert16.Interior Hilbert16.Interior.Scene
namespace Speissegger.Scalar
open Dulac

theorem analytic_oriented {V : Plane → Plane} (b : Bool) {q : Plane}
    (h : AnalyticAt ℝ V q) : AnalyticAt ℝ (oriented b V) q := by
  cases b
  · exact h.neg
  exact h

variable {𝒱 : System} {U : Generic 𝒱.Index} {t z : Point 𝒱.Index → ℝ} {b : Bool}

structure LocalFrame (𝒱 : System) (U : Generic 𝒱.Index) (t z : Point 𝒱.Index → ℝ) (b : Bool) : Prop where
  clock : Realized U t
  state : Realized U z
  vertical : ∀ᶠ x in U.tested, ((𝒱.V x.1) x.2).1 ≠ 0
  inc : ∀ᶠ x in U.tested, 0 < speed t x (oriented b (𝒱.V x.1) x.2)
  cross : ∀ᶠ x in U.tested, transverse t z x

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure OnFrame (𝒱 : System) (t z : Point 𝒱.Index → ℝ) (D : Frame P) (p : P) (a : 𝒱.Index)
    (S : Set Plane) : Prop where
  time : ∀ x ∈ S, D.time p x = t (a,x)
  state : ∀ x ∈ S, D.state p x = z (a,x)
  dt : ∀ x ∈ S, ∀ v, fderiv ℝ (D.time p) x v = speed t (a,x) v
  dz : ∀ x ∈ S, ∀ v, fderiv ℝ (D.state p) x v = speed z (a,x) v

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

theorem LocalFrame.cover {M : Set Bridge.Atom} (H : LocalFrame 𝒱 U t z b) (q : 𝒱.Index → Q) {ok : Point 𝒱.Index → Prop}
    (he : ∀ᶠ x in U.tested, ok x)
    (ht : ∀ (P : FiniteSpace) (D : Frame P.X) (g : P.X →L[ℝ] Q), Bridge.Framed D →
      ∃ T : Terminal P.X, Bridge.WrittenEntry M T.entry ∧
      ∀ a p S, g p = q a → D.Regular p (oriented b (𝒱.V a)) S → OnFrame 𝒱 t z D p a S →
      (∀ x ∈ S, ok (a,x)) → ∀ x y, Surface.Runs (oriented b (𝒱.V a)) S x y →
        T.entry.test p (oriented b (𝒱.V a)) S x y) : coveredOn 𝒱 M U := by
  obtain ⟨A⟩ := H.clock.pair H.state
  obtain ⟨I,hi,ha⟩ := (𝒱.patches id U).patch
    (H.vertical.and (A.exactAt.and (H.inc.and (H.cross.and he))))
  let W := A.param.X × Q
  refine ⟨I.test,I.decides,I.supports,⟨pack W,fun a => (A.pick a,q a),
    fun a x hx => (hi a x (interior_subset hx)).1,ha,fun P g => ?_⟩⟩
  let k : P.X →L[ℝ] A.param.X := (ContinuousLinearMap.fst ℝ _ _).comp g
  let l : P.X →L[ℝ] Q := (ContinuousLinearMap.snd ℝ _ _).comp g
  obtain ⟨T,hw,hT⟩ := ht P (A.frame k) l (A.framed k)
  refine ⟨1,fun _ => T,fun _ => hw,fun a p hp x y hr => ?_⟩
  let J := interior (region I.test a)
  have hk : k p = A.pick a := congrArg Prod.fst hp
  have hl : l p = q a := congrArg Prod.snd hp
  have hj := fun u (hu : u ∈ J) => (hi a u (interior_subset hu)).2
  have he (u) (hu : u ∈ J) : A.agrees (a,u) := (hj u hu).1
  have hR : (A.frame k).Regular p (oriented b (𝒱.V a)) J :=
    A.regular k hk isOpen_interior he (fun u hu => analytic_oriented b (ha a u hu))
      (fun u hu => (hj u hu).2.1) (fun u hu => (hj u hu).2.2.1)
  have hF : OnFrame 𝒱 t z (A.frame k) p a J :=
    ⟨fun u hu => (A.matched k hk (he u hu)).2.1,fun u hu => (A.matched k hk (he u hu)).2.2,
      fun _ hu v => (A.derivative k hk isOpen_interior he hu v).1,
      fun _ hu v => (A.derivative k hk isOpen_interior he hu v).2⟩
  have h := hT a p J hl hR hF (fun u hu => (hj u hu).2.2.2)
  refine ⟨J,Subset.rfl,0,?_⟩
  cases b
  · exact .inr (h y x (Assembly.reverse_run hr))
  exact .inl (h x y hr)

theorem orient_speed {x : Point 𝒱.Index} {u : ℝ}
    (h : speed z x ((𝒱.V x.1) x.2) = u*speed t x ((𝒱.V x.1) x.2)) (b : Bool) :
    speed z x (oriented b (𝒱.V x.1) x.2) = u*speed t x (oriented b (𝒱.V x.1) x.2) := by
  cases b
  · simp [oriented,speed_neg,h]
  exact h

theorem LocalFrame.stationary (H : LocalFrame 𝒱 U t z b)
    (hs : ∀ᶠ x in U.tested, speed z x (𝒱.V x.1 x.2) = 0) : covered 𝒱 U := by
  intro M hM
  refine H.cover (fun _ => (0 : ℝ)) hs (fun P D _ hD => ?_)
  obtain ⟨T,hw,hT⟩ := identity_transfer D hM hD
  refine ⟨T,hw,fun a p S _ hR hF hh x y _ => hT _ _ _ x y hR ?_⟩
  intro u hu
  rw [hF.dz u hu]
  cases b <;> simp only [oriented,Bool.false_eq_true,↓reduceIte,Pi.neg_apply,speed_neg,hh u hu,neg_zero]

end Speissegger.Scalar
