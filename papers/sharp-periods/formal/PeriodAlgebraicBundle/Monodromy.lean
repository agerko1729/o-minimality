module

public import PeriodAlgebraicBundle.Transport
public import PeriodAlgebraicBundle.Periods

@[expose] public section

/-! # Transport in the fundamental groupoid -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

variable (F : Connection M)

def fiber (p : Schemes.Point X) : Dual M p ≃ (Total.base (F := F) ⁻¹' {p}) :=
  Equiv.ofBijective (fun a => ⟨⟨p,a⟩,rfl⟩) ⟨fun _ _ he => eq_of_heq (Total.mk.inj (congrArg Subtype.val he)).2,by
    rintro ⟨⟨q,b⟩,e⟩
    change q = p at e
    subst q
    exact ⟨b,rfl⟩⟩

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    {x y z : Schemes.Point X}

def monodromy (γ : Path.Homotopic.Quotient x y) : Dual M x ≃ Dual M y :=
  (fiber F x).trans ((Equiv.ofBijective _ ((covering F).monodromy_bijective γ)).trans (fiber F y).symm)

theorem monodromy_eq (γ : Path.Homotopic.Quotient x y) (a : Dual M x) :
    fiber F y (monodromy F γ a) = (covering F).monodromy γ (fiber F x a) := (fiber F y).apply_symm_apply _

theorem monodromy_refl (a : Dual M x) : monodromy F (.refl x) a = a := by
  apply (fiber F x).injective
  rw [monodromy_eq,IsCoveringMap.monodromy_refl]; rfl

theorem monodromy_trans (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z) (a : Dual M x) :
    monodromy F (γ.trans δ) a = monodromy F δ (monodromy F γ a) := by
  apply (fiber F z).injective
  rw [monodromy_eq,monodromy_eq,monodromy_eq,IsCoveringMap.monodromy_trans_apply]

theorem along_monodromy (γ : Path x y) (w : ∀ t, Dual M (γ t)) (h : Along F γ w) {a : Dual M x}
    (he : HEq (w 0) a) : HEq (w 1) (monodromy F (.mk γ) a) := by
  let q : C(unitInterval,Total F) := ⟨lift γ w,(along_iff ..).mp ⟨h,γ.continuous⟩⟩
  have h₀ : q 0 = (fiber F x a).val := by
    change Total.mk (γ 0) (w 0) = Total.mk x a
    exact Total.mk.injEq .. |>.mpr ⟨γ.source,he⟩
  have e := (covering F).monodromy_eq_apply_one (γ := γ) (Γ := q) (e := fiber F x a) rfl h₀
  rw [← monodromy_eq] at e
  exact (Total.mk.inj e.symm).2

end SharpPeriods.AlgebraicBundle


end

/-! ## Linear parallel transport on homotopy classes -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open SharpLN.LN AlgebraicGeometry
open scoped Schemes AlgebraicGeometry

variable {X : Schemes.Space} {M : X.left.Modules}

variable {x y : Schemes.Point X}

theorem add_heq {a b : Dual M x} {u v : Dual M y} (h : x = y) (hu : HEq a u) (hv : HEq b v) :
    HEq (a+b) (u+v) := by subst y; rw [eq_of_heq hu,eq_of_heq hv]

theorem smul_heq (c : ℂ) {a : Dual M x} {u : Dual M y} (h : x = y) (hu : HEq a u) :
    HEq (c • a) (c • u) := by subst y; rw [eq_of_heq hu]

variable (F : Connection M) [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem path (γ : Path x y) (a : Dual M x) :
    ∃ w : ∀ t, Dual M (γ t), Along F γ w ∧ HEq (w 0) a ∧ HEq (w 1) (monodromy F (.mk γ) a) := by
  obtain ⟨w,⟨hw,h₀⟩,_⟩ := continuation F γ γ.continuous (cast (congrArg (Dual M) γ.source.symm) a)
  have he : HEq (w 0) a := h₀.heq.trans (cast_heq _ a)
  exact ⟨w,hw,he,along_monodromy F γ w hw he⟩

/-- Parallel transport in the actual complex dual fibers. -/
def parallel (p : Path.Homotopic.Quotient x y) : Dual M x ≃ₗ[ℂ] Dual M y where
  __ := monodromy F p
  map_add' a b := by
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨w,hw,h₀,h₁⟩ := path F γ a
    obtain ⟨u,hu,e₀,e₁⟩ := path F γ b
    have he := along_monodromy F γ _ (hw.add hu γ.continuous) (add_heq γ.source h₀ e₀)
    exact eq_of_heq (he.symm.trans (add_heq γ.target h₁ e₁))
  map_smul' c a := by
    obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨w,hw,h₀,h₁⟩ := path F γ a
    have he := along_monodromy F γ _ (hw.smul γ.continuous c) (smul_heq c γ.source h₀)
    exact eq_of_heq (he.symm.trans (smul_heq c γ.target h₁))

theorem parallel_refl : parallel F (.refl x) = LinearEquiv.refl ℂ (Dual M x) :=
  LinearEquiv.ext (monodromy_refl F)

theorem parallel_trans {z : Schemes.Point X} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    parallel F (p.trans q) = (parallel F p).trans (parallel F q) :=
  LinearEquiv.ext (monodromy_trans F p q)

end SharpPeriods.AlgebraicBundle


end

/-! ## Scalar branches on an incidence -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Test
open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (T : Test X k) (ω : Fin v → Γ(M,T.O)) (F : Connection M) (f : RealSpace k → Space v)

abbrev Source := {z : RealSpace k × Schemes.Point X // T.allowed z.1 z.2}

def liftPoint : C(T.Source,Schemes.Point X) := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩

def carrying {x y : T.Source} (γ : Path.Homotopic.Quotient x y) : Dual M x.val.2 ≃ₗ[ℂ] Dual M y.val.2 :=
  parallel F (γ.map T.liftPoint)

def From (x : T.Source) (a : Dual M x.val.2) :=
  ∀ y : T.Source, ∀ γ : Path.Homotopic.Quotient x y, T.read ω y.val.2 (T.carrying F γ a) = f y.val.1

omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
private theorem reads {p q : Schemes.Point X} (h : p = q) {a : Dual M p} {b : Dual M q} (e : HEq a b) :
    T.read ω p a = T.read ω q b := by
  subst q
  rw [eq_of_heq e]

theorem single_iff : T.Single ω F f ↔ ∀ x : T.Source, ∃ a, T.From ω F f x a := by
  constructor
  · intro h x
    obtain ⟨a,ha⟩ := h _ _ x.property
    refine ⟨a,fun y γ => ?_⟩
    obtain ⟨δ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    let p := δ.map T.liftPoint.continuous
    let u := fun t => (δ t).val.1
    have hu : Continuous u := (continuous_fst.comp continuous_subtype_val).comp δ.continuous
    obtain ⟨w,h₀,hw,he⟩ := ha u p hu p.continuous (by simp [u]) p.source (fun t => (δ t).property)
    have h₁ := along_monodromy F p w hw h₀
    have e := (reads T ω p.target h₁).symm.trans he
    change T.read ω _ (monodromy F (.mk p) a) = f y.val.1
    simpa only [u,Path.target] using e
  intro h x p hp
  let z : T.Source := ⟨(x,p),hp⟩
  obtain ⟨a,ha⟩ := h z
  refine ⟨a,fun γ δ hγ hδ h₀ k₀ hh => ?_⟩
  let y : T.Source := ⟨(γ 1,δ 1),hh 1⟩
  let q : Path z y := {
    toFun := fun t => ⟨(γ t,δ t),hh t⟩
    continuous_toFun := (hγ.prodMk hδ).subtype_mk _
    source' := Subtype.ext (Prod.ext h₀ k₀)
    target' := rfl }
  let d := q.map T.liftPoint.continuous
  obtain ⟨w,hw,he,hh'⟩ := path F d a
  exact ⟨w,he,hw,(reads T ω d.target hh').trans (ha y (.mk q))⟩

end SharpPeriods.AlgebraicBundle.Test


end

/-! ## Initial values and scalar monodromy on a path component -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Test
open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}

variable [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (T : Test X k) (ω : Fin v → Γ(M,T.O)) (F : Connection M) (f : RealSpace k → Space v)
    {x y z : T.Source}

theorem carrying_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    T.carrying F (p.trans q) = (T.carrying F p).trans (T.carrying F q) := by
  have h : (p.trans q).map T.liftPoint = (p.map T.liftPoint).trans (q.map T.liftPoint) := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q T.liftPoint.continuous)
  unfold carrying
  rw [h]
  exact parallel_trans F (p.map T.liftPoint) (q.map T.liftPoint)

theorem based {ι : Type} (x : ι → T.Source) (a : ∀ i, Dual M (x i).val.2)
    (cover : ∀ y, ∃ i, Joined (x i) y) (he : ∀ i, T.From ω F f (x i) (a i)) : T.Single ω F f := by
  apply (T.single_iff ω F f).mpr
  intro y
  obtain ⟨i,⟨γ⟩⟩ := cover y
  refine ⟨T.carrying F (.mk γ) (a i),fun z δ => ?_⟩
  have e := he i z ((Path.Homotopic.Quotient.mk γ).trans δ)
  rw [carrying_trans] at e
  exact e

def Independent (a : Dual M x.val.2) :=
  ∀ (y : T.Source) (p q : Path.Homotopic.Quotient x y),
    T.read ω _ (T.carrying F p a) = T.read ω _ (T.carrying F q a)

def Invariant (a : Dual M x.val.2) :=
  ∀ (y : T.Source) (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient x x),
    T.read ω _ (T.carrying F p (T.carrying F q a)) = T.read ω _ (T.carrying F p a)

theorem invariant_iff (a : Dual M x.val.2) : T.Invariant ω F a ↔ T.Independent ω F a := by
  constructor
  · intro h y p q
    have e := h y q (p.trans q.symm)
    rw [← LinearEquiv.trans_apply,← carrying_trans,Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl] at e
    exact e
  intro h y p q
  have e := h y (q.trans p) p
  rw [carrying_trans] at e
  exact e

end SharpPeriods.AlgebraicBundle.Test
