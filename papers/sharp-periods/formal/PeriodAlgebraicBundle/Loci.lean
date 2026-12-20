module

public import PeriodAlgebraicBundle.Monodromy

@[expose] public section

/-! # Semialgebraic restrictions on the complex points of a scheme -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Locus

open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description Boxes Converse
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}

abbrev Domain (X : Schemes.Space) (k : ℕ) := Set (RealSpace k × Schemes.Point X)
abbrev Reading (M : X.left.Modules) (k v : ℕ) := RealSpace k → (p : Schemes.Point X) → Dual M p → Space v

def incidence (T : Test X k) : Domain X k := {z | T.allowed z.1 z.2}

variable (U : Domain X k) (ω : Reading M k v)

def domain := Prod.fst '' U

/-- A finite union of semialgebraic restrictions in coordinate neighborhoods.
No single affine open has to contain the locus. -/
def Semialgebraic : Prop := ∃ J : Finset (Test X k), U = ⋃ T ∈ J, incidence T

def Piece (T : Test X k) : Prop :=
  incidence T ⊆ U ∧ ∃ s : Fin v → Γ(M,T.O), ∀ x p, T.allowed x p → ω x p = T.read s p

/-- The evaluated algebraic sections may be local to each piece. -/
def Charted : Prop := ∃ J : Finset (Test X k), U ⊆ ⋃ T ∈ J, incidence T ∧ ∀ T ∈ J, Piece U ω T

theorem Charted.semi (h : Charted U ω) : Semialgebraic U := by
  obtain ⟨J,hj,h⟩ := h
  exact ⟨J,hj.antisymm (iUnion₂_subset fun T hT => (h T hT).1)⟩

theorem finite_cover {ι : Type*} [Finite ι] (T : ι → Test X k) (ht : U ⊆ ⋃ i, incidence (T i))
    (he : ∀ i, Piece U ω (T i)) : Charted U ω := by
  let _ := Fintype.ofFinite ι
  refine ⟨Finset.univ.image T,fun z hz => ?_,fun t h => ?_⟩
  · obtain ⟨i,h⟩ := mem_iUnion.mp (ht hz)
    exact mem_iUnion₂.mpr ⟨T i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩,h⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact he i

theorem charted_union {ι : Type*} [Finite ι] (W : ι → Domain X k) (h : ∀ i, Charted (W i) ω) :
    Charted (⋃ i, W i) ω := by
  choose J hj hT using h
  let L := (i : ι) × J i
  refine finite_cover _ _ (fun j : L => j.2.val) ?_ ?_
  · rintro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    obtain ⟨T,hj',hz⟩ := mem_iUnion₂.mp (hj i hi)
    exact mem_iUnion.mpr ⟨⟨i,T,hj'⟩,hz⟩
  rintro ⟨i,T,hj'⟩
  exact ⟨(hT i T hj').1.trans (subset_iUnion W i),(hT i T hj').2⟩

/-- Restrictions and local sections given separately around the scheme
points of a quasicompact open need no atlas or prescribed finite cover. -/
theorem of_local (O : X.left.Opens) (hc : IsCompact (O : Set X.left))
    (hs : ∀ z ∈ U, Schemes.origin z.2 ∈ O)
    (ht : ∀ q ∈ O, ∃ V : X.left.Opens, q ∈ V ∧
      Charted {z | z ∈ U ∧ Schemes.origin z.2 ∈ V} ω) : Charted U ω := by
  choose V hv h using fun q : O => ht q q.property
  obtain ⟨J,hJ⟩ := hc.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hv ⟨x,hx⟩⟩)
  let W := fun i : J => {z | z ∈ U ∧ Schemes.origin z.2 ∈ V i.val}
  have he : U = ⋃ i, W i := by
    ext z
    rw [mem_iUnion]
    constructor
    · intro hz
      obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp (hJ (hs _ hz))
      exact ⟨⟨j,hj⟩,hz,hy⟩
    exact fun ⟨_,h,_⟩ => h
  rw [he]
  exact charted_union ω W (fun i => h i.val)

def sections {O : X.left.Opens} (s : Fin v → Γ(M,O)) : Reading M k v := fun _ _ a i => a.eval (s i)

theorem Semialgebraic.sections (h : Semialgebraic U) (s : Fin v → Γ(M,⊤)) :
    Charted U (sections s) := by
  obtain ⟨J,he⟩ := h
  refine ⟨J,he.subset,fun T hT => ⟨?_,fun i => Stalk.cut M le_top (s i),?_⟩⟩
  · rw [he]
    exact fun _ hz => mem_iUnion₂.mpr ⟨T,hT,hz⟩
  intro x p hp
  funext a i
  exact (Dual.restrict a le_top hp.1 _).symm

end SharpPeriods.AlgebraicBundle.Locus


end

/-! ## Monodromy on restrictions crossing affine charts -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Locus

open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description Boxes Converse
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    (U : Domain X k) (ω : Reading M k v) (F : Connection M)

def up : C(U,Schemes.Point X) := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩

def carry {x y : U} (γ : Path.Homotopic.Quotient x y) : Dual M x.val.2 ≃ₗ[ℂ] Dual M y.val.2 :=
  parallel F (γ.map (up U))

theorem carry_trans {x y z : U} (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    carry U F (p.trans q) = (carry U F p).trans (carry U F q) := by
  have h : (p.trans q).map (up U) = (p.map (up U)).trans (q.map (up U)) := by
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans p q (up U).continuous)
  unfold carry
  rw [h]
  exact parallel_trans F (p.map (up U)) (q.map (up U))

def From (P : RealSpace k → Space v → Prop) (x : U) (a : Dual M x.val.2) :=
  ∀ (y : U) (p : Path.Homotopic.Quotient x y), P y.val.1 (ω y.val.1 y.val.2 (carry U F p a))

def Branch (P : RealSpace k → Space v → Prop) := ∀ x : U, ∃ a, From U ω F P x a

def Single (f : RealSpace k → Space v) := Branch U ω F (fun t w => w = f t)

theorem based {P : RealSpace k → Space v → Prop} {ι : Type*} (x : ι → U) (a : ∀ i, Dual M (x i).val.2)
    (cover : ∀ y, ∃ i, Joined (x i) y) (he : ∀ i, From U ω F P (x i) (a i)) : Branch U ω F P := by
  intro y
  obtain ⟨i,⟨γ⟩⟩ := cover y
  refine ⟨carry U F (.mk γ) (a i),fun z δ => ?_⟩
  have e := he i z ((Path.Homotopic.Quotient.mk γ).trans δ)
  rw [carry_trans] at e
  exact e

variable {U ω F} {P : RealSpace k → Space v → Prop}

omit [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M] in
private theorem same (z : RealSpace k) {p q : Schemes.Point X} (h : p = q) {a : Dual M p} {b : Dual M q} (e : HEq a b) :
    ω z p a = ω z q b := by
  subst q
  rw [eq_of_heq e]

theorem Branch.paths (h : Branch U ω F P) (x : RealSpace k) (p : Schemes.Point X) (hx : (x,p) ∈ U) :
    ∃ a : Dual M p, ∀ (γ : unitInterval → RealSpace k) (δ : unitInterval → Schemes.Point X),
      Continuous γ → Continuous δ → γ 0 = x → δ 0 = p → (∀ t, (γ t,δ t) ∈ U) →
      ∃ w : ∀ t, Dual M (δ t), HEq (w 0) a ∧ Along F δ w ∧ P (γ 1) (ω (γ 1) (δ 1) (w 1)) := by
  let z : U := ⟨(x,p),hx⟩
  obtain ⟨a,ha⟩ := h z
  refine ⟨a,fun γ δ hγ hδ h₀ k₀ hh => ?_⟩
  let y : U := ⟨(γ 1,δ 1),hh 1⟩
  let q : Path z y := {
    toFun := fun t => ⟨(γ t,δ t),hh t⟩
    continuous_toFun := (hγ.prodMk hδ).subtype_mk _
    source' := Subtype.ext (Prod.ext h₀ k₀)
    target' := rfl }
  let d := q.map (up U).continuous
  obtain ⟨w,hw,he,hh'⟩ := path F d a
  have e : ω (γ 1) (δ 1) (w 1) = ω (γ 1) y.val.2 (carry U F (.mk q) a) := same _ d.target hh'
  exact ⟨w,he,hw,e.symm ▸ ha y (.mk q)⟩

def Local (F : Connection M) (g : ∀ x : U, Dual M x.val.2) := Along F (up U) g

theorem Local.branch {g : ∀ x : U, Dual M x.val.2} (hg : Local F g)
    (he : ∀ x : U, P x.val.1 (ω x.val.1 x.val.2 (g x))) : Branch U ω F P := by
  intro x
  refine ⟨g x,fun y p => ?_⟩
  obtain ⟨q,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  let δ := q.map (up U).continuous
  have h : Along F δ (fun z => g (q z)) := by
    intro z
    obtain ⟨O,ho,hO,f,hf,hh⟩ := hg (q z)
    exact ⟨O,ho,hO,f,hf,q.continuous.continuousAt.eventually hh⟩
  have h₀ : HEq (g (q 0)) (g x) := by rw [q.source]
  have h₁ : HEq (g (q 1)) (g y) := by rw [q.target]
  have hh := along_monodromy F δ _ h h₀
  have e : carry U F (.mk q) (g x) = g y := eq_of_heq (hh.symm.trans h₁)
  rw [e]
  exact he y

end SharpPeriods.AlgebraicBundle.Locus


end

/-! ## Decomposing a global period without a global choice of cycle -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Locus

open SharpLN.LN CategoryTheory AlgebraicGeometry Volumes Stokes.Description Boxes Converse
open scoped AlgebraicGeometry Schemes

variable {X : Schemes.Space} {M : X.left.Modules} {k v m : ℕ}
    [Smooth X.hom] [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]
    {U : Domain X k} {ω : Reading M k v} {F : Connection M}
    {E : Set (RealSpace ((k+m)+(v+v)))} {V : RealSpace k → RealSpace m → Prop}

def Period (U : Domain X k) (ω : Reading M k v) (F : Connection M)
    (E : Set (RealSpace ((k+m)+(v+v)))) (V : RealSpace k → RealSpace m → Prop) :=
  Branch U ω F (fun t w => ∀ z, Bundle.read E t w z ↔ V t z)

theorem Period.localize (h : Period U ω F E V) {T : Test X k} (hT : Piece U ω T) :
    ∃ s : Fin v → Γ(M,T.O), T.Period s F E V := by
  obtain ⟨ht,s,hs⟩ := hT
  refine ⟨s,fun x p hx => ?_⟩
  obtain ⟨a,ha⟩ := Branch.paths h x p (ht hx)
  refine ⟨a,fun γ δ hγ hδ e₀ h₀ hh => ?_⟩
  obtain ⟨w,hw,he,hv⟩ := ha γ δ hγ hδ e₀ h₀ (fun t => ht (hh t))
  rw [hs _ _ (hh 1)] at hv
  exact ⟨w,hw,he,hv⟩

/-- Intermediate values are allowed to be multivalued. Only membership
in the projected relation must be independent of the path. -/
theorem assemble (hf : DefinableFrames F) (hs : Charted U ω) (he : Def Leaves E) (h : Period U ω F E V) :
    Def Leaves (Continuation.outputs (domain U) V) := by
  obtain ⟨J,hj,hT⟩ := hs
  have hu : domain U = ⋃ j : J, j.val.domain := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨⟨x,p⟩,hx,rfl⟩
      obtain ⟨T,ht,ha⟩ := mem_iUnion₂.mp (hj hx)
      exact ⟨⟨T,ht⟩,p,ha⟩
    rintro ⟨⟨T,ht⟩,p,hp⟩
    exact ⟨(x,p),(hT T ht).1 hp,rfl⟩
  refine General.outputs_union hu fun j => ?_
  obtain ⟨s,hp⟩ := h.localize (hT _ j.property)
  exact j.val.assemble s F (j.val.sufficient F hf) he hp

variable {f : RealSpace k → Space v}

theorem Single.period (hf : Single U ω F f) :
    Period U ω F (Bundle.outputEquals k v) (fun t y => y = Grid.split (f t)) := by
  intro x
  obtain ⟨a,ha⟩ := hf x
  refine ⟨a,fun y p z => ?_⟩
  have e : ω y.val.1 y.val.2 (carry U F p a) = f y.val.1 := ha y p
  simp [Bundle.outputEquals,Bundle.read,e]

theorem graph (hf : DefinableFrames F) (hs : Charted U ω) (h : Single U ω F f) :
    Def Leaves (Cycles.mapGraph (domain U) (Grid.split ∘ f)) :=
  assemble hf hs (Def.signs Leaves (Bundle.output_test k v).choose_spec) h.period

theorem global (hf : DefinableFrames F) (hs : Semialgebraic U) {s : Fin v → Γ(M,⊤)}
    (h : Single U (sections s) F f) : Def Leaves (Cycles.mapGraph (domain U) (Grid.split ∘ f)) :=
  graph hf (hs.sections U s) h

theorem test (T : Test X k) (s : Fin v → Γ(M,T.O)) (h : T.Single s F f) :
    Single (incidence T) (sections s) F f := (T.single_iff s F f).mp h

end SharpPeriods.AlgebraicBundle.Locus
