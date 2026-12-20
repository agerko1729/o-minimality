module

public import PeriodAlgebraicBundle.Criterion
public import PeriodAlgebraicBundle.Monodromy
public import PeriodCurveTest.Equivalence

@[expose] public section

/-!
# Morphism criteria by parallel transport and the étalé topology
-/

namespace SharpPeriods.RationalTransport

open Set Function Filter AlgebraicBundle AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Morphisms of the sheaves of horizontal solutions
-/

section tBasic

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M N : X.left.Modules}

abbrev Family (M N : X.left.Modules) := ∀ x, Dual M x →ₗ[ℂ] Dual N x
abbrev FamilyEquiv (M N : X.left.Modules) := ∀ x, Dual M x ≃ₗ[ℂ] Dual N x

def Preserves (F : Connection M) (G : Connection N) (e : Family M N) :=
  ∀ O, IsOpen O → ∀ g, Horizontal F O g → Horizontal G O (fun x => e x (g x))

variable {F : Connection M} {G : Connection N} {e : Family M N}

theorem localized {O : Set (Schemes.Point X)} {g : DualSection N}
    (h : ∀ y ∈ O, ∃ W, y ∈ W ∧ ∃ u, Horizontal G W u ∧ ∀ᶠ z in 𝓝 y, g z = u z) :
    Horizontal G O g := by
  constructor
  · intro _ p x hp hx U hu a
    obtain ⟨W,hW,u,hg,he⟩ := h _ hx
    apply (hg.analytic p x hp hW U hu a).congr
    filter_upwards [hp.continuous.eventually he] with y hy
    rw [hy]
  intro _ p x hp hx U hu v δ hd a
  obtain ⟨W,hW,u,hg,he⟩ := h _ hx
  have hv : (fun z => (g (p z)).eval a) =ᶠ[𝓝 x] (fun z => (u (p z)).eval a) :=
    (hp.continuous.eventually he).mono fun y hy => congrArg (fun w : Dual N (p y) => w.eval a) hy
  rw [hv.fderiv_eq,he.self_of_nhds,hg.rule p x hp hW U hu v δ hd]

theorem Preserves.along (h : Preserves F G e) {Z : Type} [TopologicalSpace Z]
    {p : Z → Schemes.Point X} {v : ∀ z, Dual M (p z)} (hv : Along F p v) :
    Along G p (fun z => e (p z) (v z)) := by
  intro z
  obtain ⟨O,ho,hp,g,hg,he⟩ := hv z
  exact ⟨O,ho,hp,_,h O ho g hg,he.mono fun y hy => congrArg (e (p y)) hy⟩

theorem same (e : Family M N) {x y : Schemes.Point X} (he : x = y) {v : Dual M x} {w : Dual M y} (h : HEq v w) :
    HEq (e x v) (e y w) := by subst y; rw [eq_of_heq h]

def space (F : Connection M) (G : Connection N) (e : Family M N) (x : Total F) : Total G :=
  ⟨x.base,e x.base x.elt⟩

theorem Preserves.continuous (h : Preserves F G e) : Continuous (space F G e) :=
  continuous_def.mpr fun _ ht O ho g hg => ht O ho _ (h O ho g hg)

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

theorem preserves_of_continuous (hc : Continuous (space F G e)) : Preserves F G e := by
  intro O ho g hg
  apply localized
  intro x hx
  obtain ⟨D,hD,_⟩ := solutions G x univ_mem
  let a := (D.basis x hD).symm (e x (g x))
  have ha : D.family a x = e x (g x) := by rw [← D.eqn x hD,LinearEquiv.apply_symm_apply]
  refine ⟨D.O,hD,D.family a,D.flat _,?_⟩
  have ht := Total.image D.opened (D.flat a)
  have he : space F G e (Total.map g x) ∈ Total.map (D.family a) '' D.O :=
    ⟨x,hD,congrArg (Total.mk x) ha⟩
  filter_upwards [(hc.continuousAt.comp (Total.cont ho hg hx)).eventually (ht.eventually_mem he)] with y hy
  obtain ⟨z,_,hz⟩ := hy
  have ee : z = y := congrArg Total.base hz
  subst z
  exact (eq_of_heq (Total.mk.inj hz).2).symm

variable [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

def Intertwines (F : Connection M) (G : Connection N) (e : Family M N) : Prop :=
  ∀ x y (p : Path.Homotopic.Quotient x y) a, e y (parallel F p a) = parallel G p (e x a)

theorem Preserves.intertwines (h : Preserves F G e) : Intertwines F G e := by
  intro x y p a
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨w,hw,he,hk⟩ := path F γ a
  exact eq_of_heq ((same e γ.target hk).symm.trans (along_monodromy G γ _ (h.along hw) (same e γ.source he)))

end tBasic

/-!
## Morphism criteria by parallel transport and the étalé topology
-/

section tAlong

open scoped Classical Topology Schemes AlgebraicGeometry
variable {X : Schemes.Space} {M N : X.left.Modules}

theorem joined (C : Chart M) (x : Schemes.Point X) (hx : x ∈ Op.locus C.U) {O : Set (Schemes.Point X)}
    (h : O ∈ 𝓝 x) : ∀ᶠ y in 𝓝 x, JoinedIn O x y := by
  obtain ⟨s,D,b,hb,hb',he,ho,hx',_⟩ := C.near x hx O h
  filter_upwards [(C.open_region s D b).eventually_mem hx'] with y hy
  have hi : (0 : SharpLN.LN.Space C.n) ∈ Metric.ball 0 b := Metric.mem_ball_self hb
  have hp := ((convex_ball _ b).isPathConnected ⟨0,hi⟩).joinedIn 0 hi (C.coord s D y) hy.2.2.2
  have hc : ContinuousOn (C.path s D) (Metric.ball 0 b) := fun _ hz => (C.path_cont s D (hb' hz)).continuousWithinAt
  have hj := (hp.map hc).mono ho.image_subset
  rwa [he,C.inverse s D b hy] at hj

theorem same_section (v : DualSection M) {x y : Schemes.Point X} (h : x = y) : HEq (v x) (v y) := by subst y; rfl

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
  [SheafOfModules.IsLocallyFree N] [SheafOfModules.IsFiniteType N]

variable {F : Connection M} {G : Connection N} {e : Family M N}

theorem send {O : Set (Schemes.Point X)} {g : DualSection M} (ho : IsOpen O) (hg : Horizontal F O g)
    {x y : Schemes.Point X} (p : Path x y) (hp : ∀ z, p z ∈ O) : parallel F (.mk p) (g x) = g y := by
  have h : Along F p (fun z => g (p z)) := fun z => ⟨O,ho,hp z,g,hg,Eventually.of_forall (fun _ => rfl)⟩
  exact eq_of_heq ((along_monodromy F p _ h (same_section g p.source)).symm.trans (same_section g p.target))

theorem Intertwines.preserves (h : Intertwines F G e) : Preserves F G e := by
  intro O ho g hg
  apply localized
  intro x hx
  obtain ⟨D,hD,hsub⟩ := solutions G x (ho.mem_nhds hx)
  let a := (D.basis x hD).symm (e x (g x))
  have ha : D.family a x = e x (g x) := by rw [← D.eqn x hD,LinearEquiv.apply_symm_apply]
  refine ⟨D.O,hD,D.family a,D.flat _,?_⟩
  obtain ⟨C,hC⟩ := neighborhood M x
  filter_upwards [joined C x hC (D.opened.mem_nhds hD)] with y hy
  obtain ⟨p,hp⟩ := hy
  rw [← send ho hg p (fun t => hsub (hp t)),h x y (.mk p),← ha,send D.opened (D.flat _) p hp]

omit [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
theorem preserves_iff : Preserves F G e ↔ Continuous (space F G e) :=
  ⟨Preserves.continuous,preserves_of_continuous⟩

theorem intertwines_iff : Intertwines F G e ↔ Preserves F G e := ⟨Intertwines.preserves,Preserves.intertwines⟩

structure Iso (F : Connection M) (G : Connection N) where
  equiv : FamilyEquiv M N
  flat : Preserves F G (fun x => (equiv x).toLinearMap)

def Iso.symm (A : Iso F G) : Iso G F where
  equiv x := (A.equiv x).symm
  flat := by
    apply Intertwines.preserves
    intro x y p v
    apply (A.equiv y).injective
    have he := A.flat.intertwines x y p ((A.equiv x).symm v)
    change A.equiv y (parallel F p _) = parallel G p (A.equiv x _) at he
    change A.equiv y ((A.equiv y).symm (parallel G p v)) = A.equiv y (parallel F p ((A.equiv x).symm v))
    rw [LinearEquiv.apply_symm_apply,he,LinearEquiv.apply_symm_apply]

def Iso.ofParallel (u : FamilyEquiv M N) (h : Intertwines F G (fun x => (u x).toLinearMap)) : Iso F G :=
  ⟨u,h.preserves⟩

end tAlong

end
end SharpPeriods.RationalTransport
