module

public import PeriodLocalPeriods.Continuation
public import PeriodSchemes.Geometry
public import PeriodDiagram.Cover

@[expose] public section

/-!
# Constant Betti transport over finitely many semialgebraic parameter pieces
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.LocalPeriods

open Set CategoryTheory AlgebraicGeometry Schemes
open scoped Classical

/-! ## Retraction of each chart over a path -/

section Motion

open SharpLN.LN
namespace Pathwise

local notation "J" => unitInterval

def interpolation (u : J) : C(J × J,J) where
  toFun z := ⟨(1-z.1.val)*u.val+z.1.val*z.2.val,
    add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.2.2) u.2.1) (mul_nonneg z.1.2.1 z.2.2.1),by
      calc
        _ ≤ (1-z.1.val)*1+z.1.val*1 := add_le_add
          (mul_le_mul_of_nonneg_left u.2.2 (sub_nonneg.mpr z.1.2.2)) (mul_le_mul_of_nonneg_left z.2.2.2 z.1.2.1)
        _ = 1 := by ring⟩
  continuous_toFun := by fun_prop

theorem interpolation_start (u v : J) : interpolation u (0,v) = u := by
  apply Subtype.ext
  change (1-(0:ℝ))*u.val+0*v.val = _
  ring

theorem interpolation_finish (u v : J) : interpolation u (1,v) = v := by
  apply Subtype.ext
  change (1-(1:ℝ))*u.val+1*v.val = _
  ring

theorem interpolation_stay (u t : J) : interpolation u (t,u) = u := by
  apply Subtype.ext
  change (1-t.val)*u.val+t.val*u.val = _
  ring

variable {G : Diagram.Shape} {a N j : ℕ} {B : Diagram.Bundle G (RealSpace a)} {U : Set (RealSpace a)}
  {F : Diagram.Coordinates B} {i : G.Node} (L : F.Local i U N j)
  {y z : RealSpace a} (γ : Path y z) (hγ : ∀ t, γ t ∈ U)

def path : C(J,U) := ⟨fun t => ⟨γ t,hγ t⟩,γ.continuous.subtype_mk _⟩

def forward : C(J × L.model,B.space γ i) where
  toFun x := ⟨(x.1,(L.parameterize (path γ hγ x.1,x.2)).val.2),
    (L.parameterize (path γ hγ x.1,x.2)).2⟩
  continuous_toFun := (continuous_fst.prodMk ((continuous_snd.comp continuous_subtype_val).comp
    (L.parameterize.continuous.comp (((path γ hγ).continuous.comp continuous_fst).prodMk continuous_snd)))).subtype_mk _

def backward : C(B.space γ i,L.model) :=
  ⟨fun x => (L.parameterize.symm (B.projectSpace (p := Subtype.val) (q := γ) (path γ hγ) (fun _ => rfl) i x)).2,
    continuous_snd.comp (L.parameterize.symm.continuous.comp (B.projectSpace (p := Subtype.val) (q := γ) (path γ hγ) (fun _ => rfl) i).continuous)⟩

theorem restore (x : B.space γ i) : forward L γ hγ (x.val.1,backward L γ hγ x) = x := by
  let v := B.projectSpace (p := Subtype.val) (q := γ) (path γ hγ) (fun _ => rfl) i x
  have he := L.parameterize.apply_symm_apply v
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact congrArg (fun q => q.val.2) he

def retract (u : J) : Diagram.Retraction (B.inside γ u i) where
  hom := ⟨fun w => forward L γ hγ (interpolation u (w.1,w.2.val.1),backward L γ hγ w.2),
    (forward L γ hγ).continuous.comp (((interpolation u).continuous.comp (continuous_fst.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
      ((backward L γ hγ).continuous.comp continuous_snd))⟩
  start x := interpolation_start u x.val.1
  finish x := by
    change forward L γ hγ (interpolation u (1,x.val.1),backward L γ hγ x) = x
    rw [interpolation_finish,restore]
  stay t x hx := by
    change interpolation u (t,x.val.1) = u
    rw [show x.val.1 = u from hx,interpolation_stay]

end Pathwise

end Motion

/-! ## Existence and uniqueness on compatible pieces -/

section Isomorphism

open SharpLN.LN
namespace Pathwise

variable {G : Diagram.Shape} {a k N : ℕ} {B : Diagram.Bundle G (RealSpace a)} (T : Diagram.Geometry B k N)
  {U : Set (RealSpace a)} {y z : RealSpace a} (γ : Path y z) (hγ : ∀ t, γ t ∈ U)

include hγ

theorem bijective (ha : T.Compatible U) (hy : y ∈ T.valid) :
    ∃ h : B.Joint γ, ∀ (u : unitInterval) t (he : γ u = t) n,
      Function.Bijective ((B.includeAt γ h u he).classes n) := by
  obtain ⟨_,L,h₀,hc⟩ := ha y (by simpa using hγ 0) hy
  have h : B.Joint γ := B.joint_change (p := Subtype.val) (q := γ) (path γ hγ) (fun _ => rfl) h₀
  have hd : (B.pull γ h).Cancel := hc.transfer (fun i j e f he =>
    (B.run_eq h e f).mpr (fun u => (B.run_eq h₀ e f).mp he (path γ hγ u)))
  let R : B.homs (p := γ) := fun u i => retract (L i).some γ hγ u
  refine ⟨h,fun u t he n => ?_⟩
  subst t
  exact B.iso h R hd u n

theorem unique (ha : T.Compatible U) (hy : y ∈ T.valid) (n : ℕ) (c : (B.fiber y).H n) :
    ∃! d, B.Travels γ n c d := by
  obtain ⟨h,hb⟩ := bijective T γ hγ ha hy
  obtain ⟨d,hd⟩ := (hb 1 z γ.target n).2 ((B.includeAt γ h 0 γ.source).classes n c)
  exact ⟨d,⟨h,hd.symm⟩,fun d' ⟨_,he⟩ => (hb 1 z γ.target n).1 (he.symm.trans hd.symm)⟩

end Pathwise

end Isomorphism

/-! ## Path-independent coordinates for every homological degree -/

section Constant

open SharpLN.LN Cycles.Size
namespace Pathwise

variable {G : Diagram.Shape} {a k N : ℕ} (B : Diagram.Bundle G (RealSpace a))

/-- A common system of coordinates for all the ordinary
diagram homology classes on a parameter piece. -/
def Constant (U : Set (RealSpace a)) (n : ℕ) := ∃ (W : Type) (e : ∀ t ∈ U, (B.fiber t).H n ≃ W),
  ∀ y z (hy : y ∈ U) (hz : z ∈ U) (γ : Path y z), (∀ t, γ t ∈ U) → ∀ c d,
    B.Travels γ n c d ↔ e y hy c = e z hz d

variable {B} (T : Diagram.Geometry B k N) {U V : Set (RealSpace a)} {d : ℕ}

theorem constant (ha : T.Compatible U) (hu : U ⊆ T.valid) (hv : U ⊆ V)
    (P : Diagram.Piece T.coords V d) (n : ℕ) : Constant B U n := by
  let e (t) (ht : t ∈ U) := Equiv.ofBijective ((B.into P.joint ⟨t,hv ht⟩).classes n)
    (B.iso P.joint P.homs P.cancel ⟨t,hv ht⟩ n)
  refine ⟨_,e,fun y z hy hz γ hγ c d => ?_⟩
  have fw (x) (h : B.Travels γ n c x) : e y hy c = e z hz x :=
    h.project B γ n P.joint (hv hy) (hv hz) (fun i => hv (hγ i))
  refine ⟨fw d,fun he => ?_⟩
  obtain ⟨x,hx,_⟩ := unique T γ hγ ha (hu hy) n c
  have eqn := (e z hz).injective ((fw x hx).symm.trans he)
  exact eqn ▸ hx

/-- One finite list of tests works simultaneously for
all homological degrees. It uses only the diagram. -/
theorem subdivision : Diagram.Refine N 241 (fun U => U ⊆ T.valid → ∀ n, Constant B U n) := by
  obtain ⟨s,hs,hS⟩ := T.cover
  have hv : Diagram.Refine N 240 (fun U => U ⊆ T.valid →
      ∃ V, U ⊆ V ∧ Nonempty (Diagram.Piece T.coords V (height N 240))) := by
    refine ⟨s,hs,fun U ⟨y,hy⟩ hu he => ?_⟩
    obtain ⟨V,_,ht,hp⟩ := hS y (he hy)
    exact ⟨V,fun x hx => ht x (hu y hy x hx),hp⟩
  refine ((T.partition.widen (by decide : 106 ≤ 240)).both hv).mp (fun U _ h he => ?_)
  obtain ⟨V,hV,⟨P⟩⟩ := h.2 he
  exact constant T h.1 he hV P

end Pathwise

end Constant

/-! ## Identification with the categorical fibers -/

section Atlas

open SharpLN.LN
namespace Atlas

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {U : Patch S}
  (A : Atlas p f U) (V : Set (RealSpace A.slots)) (n : ℕ)

def parameterPiece := {s : U.parameter | atSlot s A.coordinates ∈ V}

def Fixed := ∃ (W : Type) (e : ∀ s ∈ A.parameterPiece V, betti p f (U.base s) n ≃ W),
  ∀ s t (hs : s ∈ A.parameterPiece V) (ht : t ∈ A.parameterPiece V) (γ : Path s t),
    (∀ i, γ i ∈ A.parameterPiece V) → ∀ c d,
      Travels p f n (γ.map U.continuous) c d ↔ e s hs c = e t ht d

theorem fixed (h : Pathwise.Constant A.layout.bundle V n) : A.Fixed V n := by
  obtain ⟨W,e,he⟩ := h
  refine ⟨W,fun s hs => (Local.comparison p f U.enter A.regions A.layout n s).symm.trans (e _ hs),
    fun s t hs ht γ hγ c d => ?_⟩
  exact (Local.travels p f U.enter A.regions A.layout n γ c d).symm.trans
    (he _ _ hs ht (γ.map (continuous_coordinates A.coordinates)) hγ _ _)

/-- Only the affine scheme diagram controls this subdivision.
No form, cohomology class or path is used in choosing the tests. -/
theorem transport : Diagram.Refine (A.layout.size 0) 241 (fun V => ∀ n, A.Fixed V n) := by
  let T := A.regions.geometry (U.projection p) A.layout 0
  exact (Pathwise.subdivision T).mp (fun Q _ h j => A.fixed Q j (h (subset_univ _) j))

end Atlas

end Atlas

/-! ## Linearity of transport -/

section Linear

open Cycles.Transport
namespace Pathwise

variable {S X Y : Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (f : Y ⟶ X) (n : ℕ)
  {x y : Point S} (γ : Path x y)

def endpoint (i : unitInterval) {s : Point S} (hs : γ i = s) :
    betti p f s n →ₗ[ℂ] (singular n).obj ((points p f).pull γ) :=
  ((singular n).map (pointIso p f s).hom ≫ (singular n).map ((points p f).includeAt γ i hs)).hom

theorem agrees (c : betti p f x n) (d : betti p f y n) :
    Travels p f n γ c d ↔ endpoint p f n γ 0 γ.source c = endpoint p f n γ 1 γ.target d := Iff.rfl

/-- When endpoint agreement is the graph of a bijection,
that bijection is necessarily complex linear. -/
def linear (e : betti p f x n ≃ betti p f y n)
    (he : ∀ c d, Travels p f n γ c d ↔ e c = d) : betti p f x n ≃ₗ[ℂ] betti p f y n where
  toEquiv := e
  map_add' a b := by
    apply (he _ _).mp
    rw [agrees,map_add,map_add]
    exact congrArg₂ (·+·) ((he _ _).mpr rfl) ((he _ _).mpr rfl)
  map_smul' r a := by
    apply (he _ _).mp
    rw [agrees,map_smul,map_smul]
    exact congrArg (r • ·) ((he _ _).mpr rfl)

end Pathwise

end Linear

/-! ## Extending arbitrary Betti classes -/

section Initial

open SharpLN.LN
namespace Atlas.Fixed

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X} {U : Patch S}
  {A : Atlas p f U} {V : Set (RealSpace A.slots)} {n : ℕ} (h : A.Fixed V n)

include h

/-- In a parameter piece one path suffices to obtain the
same complex-linear isomorphism along every such path. -/
theorem linear {s t : U.parameter} (γ : Path s t) (hγ : ∀ i, γ i ∈ A.parameterPiece V) :
    ∃! L : betti p f (U.base s) n ≃ₗ[ℂ] betti p f (U.base t) n,
      ∀ (δ : Path s t), (∀ i, δ i ∈ A.parameterPiece V) → ∀ c d, Travels p f n (δ.map U.continuous) c d ↔ L c = d := by
  have hs : s ∈ A.parameterPiece V := by simpa using hγ 0
  have ht : t ∈ A.parameterPiece V := by simpa using hγ 1
  obtain ⟨W,e,he⟩ := h
  let l := (e s hs).trans (e t ht).symm
  have hl (δ : Path s t) (hd : ∀ i, δ i ∈ A.parameterPiece V) (c d) :
      Travels p f n (δ.map U.continuous) c d ↔ l c = d :=
    (he s t hs ht δ hd c d).trans (e t ht).symm_apply_eq.symm
  refine ⟨Pathwise.linear p f n (γ.map U.continuous) l (hl γ hγ),hl,fun M hM => ?_⟩
  exact LinearEquiv.ext fun c => (hM γ hγ _ _).mp ((hl γ hγ _ _).mpr rfl)

/-- An arbitrary initial class extends to a flat assignment
on the whole piece. -/
theorem flatClass (s : U.parameter) (hs : s ∈ A.parameterPiece V) (c : betti p f (U.base s) n) :
    ∃ x : ∀ t ∈ A.parameterPiece V, betti p f (U.base t) n, x s hs = c ∧
      ∀ v w (hv : v ∈ A.parameterPiece V) (hw : w ∈ A.parameterPiece V) (γ : Path v w),
        (∀ i, γ i ∈ A.parameterPiece V) → Travels p f n (γ.map U.continuous) (x v hv) (x w hw) := by
  obtain ⟨W,e,he⟩ := h
  refine ⟨fun t ht => (e t ht).symm (e s hs c),(e s hs).symm_apply_apply c,fun v w hv hw γ hγ => ?_⟩
  exact (he _ _ hv hw γ hγ _ _).mpr ((e v hv).apply_symm_apply _ |>.trans ((e w hw).apply_symm_apply _).symm)

end Atlas.Fixed

end Initial

/-! ## Paths in the original base -/

section Paths

open SharpLN.LN
namespace Atlas

variable {S X Y : Space} [LocallyOfFiniteType S.hom] {p : X ⟶ S} {f : Y ⟶ X}
  {U : Patch S} [IsOpenImmersion U.enter.left] (A : Atlas p f U) (V : Set (RealSpace A.slots))

def pieceImage := U.base '' A.parameterPiece V

omit [LocallyOfFiniteType S.hom] in
theorem lift_path {s t : U.parameter} (γ : Path (U.base s) (U.base t)) (hγ : ∀ i, γ i ∈ A.pieceImage V) :
    ∃ δ : Path s t, (∀ i, δ i ∈ A.parameterPiece V) ∧ δ.map U.continuous = γ := by
  choose g hg he using hγ
  have h : Continuous g := (along_embedding U.enter).continuous_iff.mpr (by
    change Continuous (U.base ∘ g)
    rw [show U.base ∘ g = γ from funext he]
    exact γ.continuous)
  let δ : Path s t := ⟨⟨g,h⟩,along_inj U.enter ((he 0).trans γ.source),along_inj U.enter ((he 1).trans γ.target)⟩
  exact ⟨δ,hg,Path.ext (funext he)⟩

def UniqueTransport (p : X ⟶ S) (f : Y ⟶ X) (V : Set (Point S)) (n : ℕ) :=
  ∀ s t (γ : Path s t), (∀ i, γ i ∈ V) → ∃! L : betti p f s n ≃ₗ[ℂ] betti p f t n,
    ∀ (δ : Path s t), (∀ i, δ i ∈ V) → ∀ c d, Travels p f n δ c d ↔ L c = d

variable {A V} {n : ℕ}

/-- Paths are in the original, possibly nonaffine base.
Their choice has no effect on transport within a piece. -/
theorem Fixed.opened (h : A.Fixed V n) : UniqueTransport p f (A.pieceImage V) n := by
  intro s t γ hγ
  obtain ⟨s',_,rfl⟩ : s ∈ A.pieceImage V := by simpa using hγ 0
  obtain ⟨t',_,rfl⟩ : t ∈ A.pieceImage V := by simpa using hγ 1
  obtain ⟨δ,hδ,_⟩ := A.lift_path V γ hγ
  obtain ⟨L,hl,_⟩ := h.linear δ hδ
  have he (η : Path (U.base s') (U.base t')) (hη : ∀ i, η i ∈ A.pieceImage V) (c d) :
      Travels p f n η c d ↔ L c = d := by
    obtain ⟨τ,hτ,rfl⟩ := A.lift_path V η hη
    exact hl τ hτ c d
  exact ⟨L,he,fun M hm => LinearEquiv.ext fun c => (hm γ hγ _ _).mp ((he γ hγ _ _).mpr rfl)⟩

theorem subdivision (A : Atlas p f U) :
    Diagram.Refine (A.layout.size 0) 241 (fun V => ∀ n, UniqueTransport p f (A.pieceImage V) n) :=
  A.transport.mp (fun _ _ h n => (h n).opened)

end Atlas

end Paths
end SharpPeriods.LocalPeriods
