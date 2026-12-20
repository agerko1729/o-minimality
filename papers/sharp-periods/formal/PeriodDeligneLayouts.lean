module

public import PeriodDeligneCech
public import PeriodPureProj

@[expose] public section

/-! # Simultaneous affine charts along every arrow of a finite scheme diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLayouts
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open scoped Schemes
variable {G : Diagram.Shape}

/-- Every finite subset has a common affine chart inside any specified open containing it. -/
def AF (X : Space) := ∀ (A U : Set X.left),A.Finite → IsOpen U → A⊆U →
    ∃c:Chart X,A⊆c.support ∧ c.support⊆U

structure Objects (G : Diagram.Shape) where
  X : G.Node → Space
  f : ∀i j,G.Edge i j → (X j ⟶ X i)

namespace Objects
variable (B : Objects G)

abbrev Tuple := ∀i,Chart (B.X i)
def Coherent (a : B.Tuple) :=
  ∀i j e,MapsTo (B.f i j e).left (a j).support (a i).support
abbrev Need := ∀i,Set (B.X i).left

def reach (s : B.Need) : ℕ → B.Need
  | 0 => s
  | n+1 => fun i => s i ∪ ⋃ j,⋃ e:G.Edge i j,(B.f i j e).left '' reach s n j

theorem seed (s : B.Need) (n) (i) : s i⊆B.reach s n i := by
  cases n
  · exact Subset.rfl
  exact subset_union_left

theorem finite (s : B.Need) (g : ∀i,(s i).Finite) (n i) : (B.reach s n i).Finite := by
  induction n generalizing i with
  | zero => exact g i
  | succ n h => exact (g i).union (finite_iUnion fun j => finite_iUnion fun _ => (h j).image _)

abbrev wanted (s : B.Need) (i) := B.reach s (DeligneColumns.index i) i

theorem closed (s : B.Need) (i j) (e : G.Edge i j) :
    MapsTo (B.f i j e).left (B.wanted s j) (B.wanted s i) := by
  intro x hx
  unfold wanted
  rw [←DeligneColumns.shift e]
  exact Or.inr (mem_iUnion₂.mpr ⟨j,e,x,hx,rfl⟩)

def compatible (a:B.Tuple) (j:G.Node) : Set (B.X j).left :=
  ⋂i,⋂e:G.Edge i j,(B.f i j e).left ⁻¹' (a i).support

theorem open_compatible (a:B.Tuple) (j) : IsOpen (B.compatible a j) :=
  isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
    (Chart.support_open _).preimage (Scheme.Hom.continuous _)

def Name (a:B.Tuple) (s:B.Need) (n:ℕ) :=
  ∀j,G.level j<n → s j⊆(a j).support ∧ (a j).support⊆B.compatible a j

theorem charts (s : B.Need) (g : ∀i,(s i).Finite)
    (r : ∀i,AF (B.X i)) : ∃a:B.Tuple,B.Coherent a ∧ ∀i,s i⊆(a i).support := by
  let t := B.wanted s
  have claim (n:ℕ) : ∃a:B.Tuple,B.Name a t n := by
    induction n with
    | zero =>
      exact ⟨fun i => (r i ∅ univ finite_empty isOpen_univ (empty_subset _)).choose,fun _ p => by omega⟩
    | succ n ih =>
      obtain ⟨a,ha⟩ := ih
      have make (j) : ∃c:Chart (B.X j),
          (G.level j=n → t j⊆c.support ∧ c.support⊆B.compatible a j) ∧ (G.level j≠n → c=a j) := by
        by_cases h:G.level j=n
        · have q : t j⊆B.compatible a j := by
            intro x hx
            refine mem_iInter₂.mpr fun i e => ?_
            exact (ha i (by have := G.order i j e;omega)).1 (B.closed s i j e hx)
          obtain ⟨c,u,v⟩ := r j _ _ (B.finite _ g _ _) (B.open_compatible a j) q
          exact ⟨c,fun _ => ⟨u,v⟩,fun e => (e h).elim⟩
        exact ⟨a j,fun e => (h e).elim,fun _ => rfl⟩
      choose b hb he using make
      refine ⟨b,fun j hj => ?_⟩
      have l : B.compatible b j=B.compatible a j := by
        unfold compatible
        refine iInter_congr fun i => iInter_congr fun e => ?_
        rw [he i (by have := G.order i j e;omega)]
      rw [l]
      by_cases h:G.level j=n
      · exact hb j h
      rw [he j h]
      exact ha j (by omega)
  obtain ⟨a,ha⟩ := claim (DeligneColumns.depth G+1)
  have z (i) := ha i (Nat.lt_succ_of_le (DeligneColumns.level_le i))
  exact ⟨a,fun i j e x hx => mem_iInter₂.mp ((z j).2 hx) i e,
    fun i => (B.seed s (DeligneColumns.index i) i).trans (z i).1⟩
end Objects

end SharpPeriods.DeligneLayouts


end

/-! ## Finite subcovers on each scheme simultaneously -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLayouts
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open scoped Schemes
variable {G : Diagram.Shape}

namespace Objects
variable (B : Objects G)
abbrev Chosen := {a:B.Tuple // B.Coherent a}
structure Layout (m:ℕ) where
  C : ∀i,Cover (B.X i) m
  maps : ∀i j e l,MapsTo (B.f i j e).left ((C j).chart l).support ((C i).chart l).support
def HasLayouts := ∃m, Nonempty (B.Layout m)
def Accessible := ∀i,∀x:(B.X i).left,∃a:B.Chosen,x∈(a.val i).support

theorem of_AF (h : ∀i,AF (B.X i)) : B.Accessible := by
  intro i x
  let s : B.Need := Function.update (fun j => (∅ : Set (B.X j).left)) i {x}
  have e : s i={x} := Function.update_self ..
  have f : ∀j,(s j).Finite := by
    intro j
    by_cases p:j=i
    · subst j;rw [e];exact finite_singleton _
    rw [show s j=∅ from Function.update_of_ne p ..]
    exact finite_empty
  obtain ⟨a,ha,t⟩ := B.charts s f h
  exact ⟨⟨a,ha⟩,t i (e.superset (mem_singleton x))⟩

theorem exists_cover [∀i,CompactSpace (B.X i).left] (h:B.Accessible) : B.HasLayouts := by
  choose s hs using fun i => PureActions.select (fun z:B.Chosen => z.val i) (h i)
  let t := Finset.univ.biUnion s
  let e := Fintype.equivFin t
  let z (l:Fin (Fintype.card t)) := (e.symm l).val
  have g (i) (x:(B.X i).left) : ∃l,x∈((z l).val i).support := by
    obtain ⟨u,hu,v⟩ := hs i x
    refine ⟨e ⟨u,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩⟩,?_⟩
    simpa only [z,Equiv.symm_apply_apply] using v
  exact ⟨Fintype.card t,⟨⟨fun i => ⟨fun l => (z l).val i,g i⟩,fun i j a l => (z l).prop i j a⟩⟩⟩
end Objects

end SharpPeriods.DeligneLayouts


end

/-! ## A common principal open around finitely many points -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLayouts
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open scoped Schemes
variable {G : Diagram.Shape}

open Filter
variable {R : Type} [CommRing R] [Algebra ℂ R]
theorem avoid (P:Ideal R) (a b:R) (h:a∉P ∨ b∉P) :
    ∀ᶠ c:ℂ in cofinite,a+c • b∉P := by
  let N := P.restrictScalars ℂ
  apply eventually_cofinite.mpr
  apply Set.Subsingleton.finite
  intro x hx y hy
  by_contra e
  have X : a+x • b∈N := not_not.mp hx
  have Y : a+y • b∈N := not_not.mp hy
  have d := N.sub_mem X Y
  rw [add_sub_add_left_eq_sub,←sub_smul] at d
  have u : b∈N := (N.smul_mem_iff (sub_ne_zero.mpr e)).mp d
  have v : a∈N := by simpa using N.sub_mem X (N.smul_mem x u)
  exact h.elim (fun h => h v) (fun h => h u)

theorem find {ι:Type} (A:Set ι) (s:A.Finite) (P:ι→Ideal R) (W:Submodule ℂ R)
    (h:∀x∈A,∃f∈W,f∉P x) : ∃f∈W, ∀x∈A,f∉P x := by
  induction A,s using Set.Finite.induction_on with
  | empty => exact ⟨0,W.zero_mem,fun _ t => t.elim⟩
  | @insert a A _ s ih =>
    obtain ⟨f,hf,t⟩ := ih (fun x hx => h x (mem_insert_of_mem _ hx))
    obtain ⟨g,hg,q⟩ := h a (mem_insert _ _)
    have good : ∀ᶠ c:ℂ in cofinite,∀x∈insert a A,f+c • g∉P x :=
      (s.insert a).eventually_all.mpr fun x hx => avoid _ _ _ (hx.elim
        (fun e => Or.inr (e.symm ▸ q)) (fun k => Or.inl (t x k)))
    obtain ⟨c,hc⟩ := good.exists
    exact ⟨_,W.add_mem hf (W.smul_mem c hg),hc⟩

theorem basic (A V:Set (PrimeSpectrum R)) (s:A.Finite) (u:IsOpen V) (h:A⊆V) :
    ∃d:R,A⊆PrimeSpectrum.basicOpen d ∧ (PrimeSpectrum.basicOpen d:Set (PrimeSpectrum R))⊆V := by
  let W := ⨅x:↥(Vᶜ),x.val.asIdeal.restrictScalars ℂ
  have belongs (d:R) : d∈W ↔ (PrimeSpectrum.basicOpen d:Set (PrimeSpectrum R))⊆V := by
    rw [show W=⨅x:↥(Vᶜ),x.val.asIdeal.restrictScalars ℂ from rfl,Submodule.mem_iInf]
    exact ⟨fun t x e => by_contra fun w => e (t ⟨x,w⟩),
      fun t x => by_contra fun w => x.prop (t w)⟩
  have each (x) (hx:x∈A) : ∃a∈W,a∉x.asIdeal := by
    obtain ⟨_,⟨d,rfl⟩,hd,e⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (h hx) u
    exact ⟨d,(belongs d).mpr e,hd⟩
  obtain ⟨d,hd,e⟩ := find A s _ W each
  exact ⟨d,e,(belongs d).mp hd⟩

end SharpPeriods.DeligneLayouts


end

/-! ## Affine and projective schemes and their locally closed subschemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLayouts
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open scoped Schemes
variable {G : Diagram.Shape}

variable {X Y : Space}
def ample (X:Space) := ∀s:Set X.left,s.Finite → ∃c:Chart X,s⊆c.support

theorem refine_open (h:ample X) : AF X := by
  intro s U hs ho hu
  obtain ⟨c,hc⟩ := h s hs
  let f := c.enter.left
  have t : (f ⁻¹' s).Finite := hs.preimage f.isOpenEmbedding.injective.injOn
  obtain ⟨d,q,r⟩ := basic (R:=c.ring) _ _ t (ho.preimage f.continuous) (preimage_mono hu)
  have : IsOpenImmersion (principal d ≫ c.enter).left := inferInstanceAs
    (IsOpenImmersion ((principal d).left ≫ c.enter.left))
  let v : Chart X := { ring := .of (Away d),enter := principal d ≫ c.enter }
  refine ⟨v,?_,?_⟩
  · intro x hx
    obtain ⟨y,rfl⟩ := hc hx
    obtain ⟨z,rfl⟩ := (principal_range d).superset (q hx)
    exact ⟨z,rfl⟩
  rintro _ ⟨z,rfl⟩
  exact r ((principal_range d).subset (mem_range_self z))

theorem affine [IsAffine X.left] : AF X := by
  apply refine_open
  obtain ⟨c,hc⟩ := PureActions.supporting (X:=X) ⊤ (isAffineOpen_top _)
  exact fun _ _ => ⟨c,fun _ _ => hc.superset (mem_univ _)⟩

theorem along (f:X⟶Y) [IsAffineHom f.left] (h:AF Y) : AF X := by
  apply refine_open
  intro s hs
  obtain ⟨c,hc,_⟩ := h _ _ (hs.image f.left) isOpen_univ (subset_univ _)
  let U := c.enter.left.opensRange
  obtain ⟨t,e⟩ := PureActions.supporting (f.left ⁻¹ᵁ U) ((isAffineOpen_opensRange _).preimage f.left)
  exact ⟨t,fun x hx => e.superset (hc (mem_image_of_mem _ hx))⟩

theorem open' (f:X⟶Y) [IsOpenImmersion f.left] (h:AF Y) : AF X := by
  apply refine_open
  intro s hs
  obtain ⟨c,hc,r⟩ := h _ _ (hs.image f.left) (IsOpenImmersion.isOpen_range f.left) (image_subset_range ..)
  let u := Schemes.lift f c.enter r
  have e : u.left ≫ f.left = c.enter.left := congrArg Over.Hom.left (Schemes.lift_fac f c.enter r)
  have : IsOpenImmersion (u.left ≫ f.left) := by rw [e];infer_instance
  have : IsOpenImmersion u.left := IsOpenImmersion.of_comp _ f.left
  refine ⟨{ring:=c.ring,enter:=u},fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := hc (mem_image_of_mem _ hx)
  refine ⟨z,f.left.isOpenEmbedding.injective ?_⟩
  exact (congrArg (fun a : _ ⟶ Y.left => a z) e).trans hz

variable {ι R:Type} [CommRing R] [Algebra ℂ R] (A:ℕ → Submodule ℂ R) [GradedRing A]
theorem proj (p:ι→R) (deg:∀i,p i∈A 1) (gen:Surjective (MvPolynomial.aeval p : MvPolynomial ι ℂ →ₐ[ℂ]R)) :
    AF (PureProj.space A) := by
  apply refine_open
  intro s hs
  let P (x : AlgebraicGeometry.Proj A) := x.asHomogeneousIdeal.toIdeal
  have each (x : AlgebraicGeometry.Proj A) : ∃d∈A 1,d∉P x := by
    have h : x∈⨆i,AlgebraicGeometry.Proj.basicOpen A (p i) := by
      rw [SmoothProj.original_cover p A deg gen];trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp h
    exact ⟨p i,deg i,hi⟩
  obtain ⟨f,hf,u⟩ := find s hs P (A 1) (fun x _ => each x)
  obtain ⟨c,hc⟩ := PureActions.supporting (X:=PureProj.space A)
    (AlgebraicGeometry.Proj.basicOpen A f) (AlgebraicGeometry.Proj.isAffineOpen_basicOpen A f hf zero_lt_one)
  exact ⟨c,fun x hx => hc.superset (u x hx)⟩

end SharpPeriods.DeligneLayouts


end

/-! ## Finite affine layouts for diagrams of quasi-projective schemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLayouts
open CategoryTheory AlgebraicGeometry Topology Schemes PureAtlas
open scoped Schemes
variable {G : Diagram.Shape}

structure Claims : Prop where
  layouts : ∀{G:Diagram.Shape}(B:Objects G)[∀i,CompactSpace (B.X i).left],
    (∀i,AF (B.X i)) → B.HasLayouts
  standard : ∀{ι R:Type} [CommRing R] [Algebra ℂ R] (A:ℕ→Submodule ℂ R) [GradedRing A]
    (p:ι→R), (∀i,p i∈A 1) → Surjective (MvPolynomial.aeval p : MvPolynomial ι ℂ →ₐ[ℂ]R) →
    AF (PureProj.space A)
  affine : ∀{X:Space}[IsAffine X.left],AF X
  subscheme : ∀{X Y:Space}(f:X⟶Y)[IsAffineHom f.left],AF Y → AF X
  opens : ∀{X Y:Space}(f:X⟶Y)[IsOpenImmersion f.left],AF Y → AF X
theorem verified : Claims :=
  ⟨fun B _ h => B.exists_cover (B.of_AF h),@proj,@affine,@along,@open'⟩

end SharpPeriods.DeligneLayouts
