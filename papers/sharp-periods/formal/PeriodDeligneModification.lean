module

public import PeriodDeligneExcision
public import PeriodRelativeBettiBaseChange.Proper
public import PeriodRelativeBettiBaseChange.Relative
public import PeriodRelativeBettiBaseChange.Diagonal
public import PeriodSchemes.FiberMap
public import PeriodDeligneTransport

@[expose] public section

/-! # Relative integral cohomology under proper modifications of schemes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneModification
open CategoryTheory Schemes AlgebraicGeometry RelativeBetti RelativeBetti.BaseChange
open scoped Schemes
variable {X Y Z T : Schemes.Space}

abbrev map (f : X ⟶ Y) : C(Schemes.Point X,Schemes.Point Y) :=
  ⟨along f,continuous_along f⟩
abbrev mark (i : Z ⟶ Y) := range (along i)
abbrev pair (i : Z ⟶ Y) := DeligneExcision.pair (mark i)
def toPair (f : X ⟶ Y) (i : Z ⟶ Y) : pair (pr₁ f i) ⟶ pair i :=
  DeligneExcision.move (map f) (fun _ h => (pull_range f i).le h)

theorem unique_away (f : X ⟶ Y) (i : Z ⟶ Y) (j : T ⟶ Y)
    [IsIso (pr₂ f j)] (h : (mark i)ᶜ⊆mark j) :
    DeligneExcision.UniqueAway (map f) (mark i) := by
  intro y hy
  obtain ⟨v,rfl⟩ := h hy
  let t := v ≫ inv (pr₂ f j)
  have ht : t ≫ pr₂ f j = v := by simp [t]
  refine ⟨along (pr₁ f j) t,?_,fun x hx => ?_⟩
  · exact (square_apply f j t).trans (congrArg (along j) ht)
  let z := join f j x v hx
  have e : z=t := (cancel_mono (pr₂ f j)).mp ((join_snd f j x v hx).trans ht.symm)
  exact (join_fst f j x v hx).symm.trans (congrArg (along (pr₁ f j)) e)

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [T2Space (Schemes.Point X)]
  [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [T2Space (Schemes.Point Y)]

theorem retract {A : Type} [TopologicalSpace A] {W : Set A}
    (h : Marked.Deforms W W) : Hyperdescent.Deforms W := by
  obtain ⟨U,hu,hU,⟨H⟩⟩ := h
  exact ⟨U,hu,hU,⟨H.toDeformation⟩⟩


variable (f : X ⟶ Y) (i : Z ⟶ Y) [UniversallyClosed f.left] [IsClosedImmersion i.left]
theorem integral_iso (h : DeligneExcision.UniqueAway (map f) (mark i)) (k : ℕ) :
    IsIso ((integral k).map (toPair f i)) := by
  let _ := IntegralChains.of_closed i
  let _ := IntegralChains.compact i
  have e := (closed_embedding i).isClosed_range
  have b := retract (Marked.deforms (fun C => Padding.image_valid C i) (fun C => Padding.image_valid C i) e)
  have a : Hyperdescent.Deforms (mark (pr₁ f i)) := by
    unfold mark
    rw [pull_range]
    exact retract (Marked.deforms (fun C => Padding.valid C f i) (fun C => Padding.valid C f i)
      (e.preimage (continuous_along f)))
  exact DeligneExcision.closed (map f) (Ultra.proper f).isClosedMap h e b a (pull_range f i) _ k

end SharpPeriods.DeligneModification


end

/-! ## Proper modifications on each fiber of an algebraic family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneModification
open CategoryTheory Schemes AlgebraicGeometry RelativeBetti RelativeBetti.BaseChange
open scoped Schemes
variable {X Y Z T : Schemes.Space}

theorem hausdorff (V : Schemes.Space) [IsSeparated V.hom] : T2Space (Schemes.Point V) := by
  let _ := affine_t2 ℂ
  let p : V ⟶ affine ℂ := Over.homMk V.hom (by
    rw [show (affine ℂ).hom=𝟙 _ from Spec.map_id _,Category.comp_id])
  have _ : IsSeparated p.left := inferInstanceAs (IsSeparated V.hom)
  exact separated p

variable (f : X ⟶ Y) (i : Z ⟶ Y) (p : Y ⟶ T) (s : Schemes.Point T)
theorem fiber_eq (x : Schemes.Point (fiber (f ≫ p) s)) :
    along (inclusion p s) (along (fiberMap p s f) x)=along f (along (inclusion (f ≫ p) s) x) := by
  simp only [along,Category.assoc,fiberMap_fac]

variable [IsClosedImmersion s.left]

theorem preimage : mark (fiberMap (f ≫ p) s (pr₁ f i)) =
    along (fiberMap p s f) ⁻¹' mark (fiberMap p s i) := by
  ext x
  change x∈range _ ↔ along (fiberMap p s f) x∈range _
  rw [fiber_mem,fiber_mem,fiber_eq,pull_range]
  rfl

def fiberArrow : pair (fiberMap (f ≫ p) s (pr₁ f i)) ⟶ pair (fiberMap p s i) :=
  DeligneExcision.move (map (fiberMap p s f)) (fun _ h => (preimage f i p s).le h)

theorem fiber_unique (h : DeligneExcision.UniqueAway (map f) (mark i)) :
    DeligneExcision.UniqueAway (map (fiberMap p s f)) (mark (fiberMap p s i)) := by
  intro y hy
  obtain ⟨x,hx,g⟩ := h (along (inclusion p s) y) (fun t => hy ((fiber_mem p s i y).mpr t))
  change along f x=_ at hx
  have t : x ∈ range (along (inclusion (f ≫ p) s)) := by
    rw [fiber_range,along_comp]
    change along p (along f x) = s
    rw [hx]
    exact (fiber_range p s).le (mem_range_self y)
  obtain ⟨v,rfl⟩ := t
  refine ⟨v,along_inj (inclusion p s) ((fiber_eq f p s v).trans hx),fun z hz => ?_⟩
  apply along_inj (inclusion (f ≫ p) s)
  exact g _ ((fiber_eq f p s z).symm.trans (congrArg (along (inclusion p s)) hz))

theorem fiber_closed (h : IsClosedMap (along f)) : IsClosedMap (along (fiberMap p s f)) := by
  intro U hu
  have e : along (fiberMap p s f) '' U = along (inclusion p s) ⁻¹'
      (along f '' (along (inclusion (f ≫ p) s) '' U)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩;exact ⟨_,⟨x,hx,rfl⟩,(fiber_eq f p s x).symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,t⟩
    exact ⟨x,hx,along_inj (inclusion p s) ((fiber_eq f p s x).trans t)⟩
  rw [e]
  exact (h _ (along_closed _ _ hu)).preimage (continuous_along _)

end SharpPeriods.DeligneModification


end

/-! ## Integral descent throughout a family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneModification
open CategoryTheory Schemes AlgebraicGeometry RelativeBetti RelativeBetti.BaseChange
open scoped Schemes
variable {X Y Z T : Schemes.Space}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
  (f : X ⟶ Y) (i : Z ⟶ Y) [UniversallyClosed f.left] [IsClosedImmersion i.left]
  (h : DeligneExcision.UniqueAway (map f) (mark i))

include h in
theorem separated_iso (k : ℕ) : IsIso ((integral k).map (toPair f i)) := by
  let _ := hausdorff X
  let _ := hausdorff Y
  exact integral_iso f i h k

variable (p : Y ⟶ T) [LocallyOfFiniteType T.hom] (s : Schemes.Point T)

include h in
theorem fiber_iso (k : ℕ) : IsIso ((integral k).map (fiberArrow f i p s)) := by
  let _ := hausdorff X
  let _ := hausdorff Y
  let _ := IntegralChains.of_closed (inclusion (f ≫ p) s)
  let _ := IntegralChains.compact (inclusion (f ≫ p) s)
  let _ := (closed_embedding (inclusion (f ≫ p) s)).isEmbedding.t2Space
  let _ := IntegralChains.of_closed (inclusion p s)
  let _ := IntegralChains.compact (inclusion p s)
  let _ := (closed_embedding (inclusion p s)).isEmbedding.t2Space
  let u := fiberMap p s f
  let j := fiberMap p s i
  have : IsClosedImmersion j.left := inferInstanceAs (IsClosedImmersion (fiberMap p s i).left)
  let _ := IntegralChains.of_closed j
  let _ := IntegralChains.compact j
  have e := (closed_embedding j).isClosed_range
  have b := retract (Marked.deforms (fun C => Padding.image_valid C j) (fun C => Padding.image_valid C j) e)
  have a : Hyperdescent.Deforms (mark (fiberMap (f ≫ p) s (pr₁ f i))) := by
    rw [preimage]
    exact retract (Marked.deforms (fun C => Padding.valid C u j) (fun C => Padding.valid C u j)
      (e.preimage (continuous_along u)))
  exact DeligneExcision.closed (map u) (fiber_closed f p s (Ultra.proper f).isClosedMap)
    (fiber_unique f i p s h) e b a (preimage f i p s) _ k

include h in
theorem canonical (k : ℕ) (M : DeligneGeometry.Mixed (lattice (pair (fiberMap (f ≫ p) s (pr₁ f i))) k)) :
    ∃!N:DeligneGeometry.Mixed (lattice (pair (fiberMap p s i)) k),
      N.Maps M (RelativeBetti.pull k (fiberArrow f i p s)) :=
  DeligneTransport.canonical _ k (fiber_iso f i h p s k) M

end SharpPeriods.DeligneModification


end

/-! ## Relative Betti comparison, with no restrictions on exceptional fibers -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneModification
open CategoryTheory Schemes AlgebraicGeometry RelativeBetti RelativeBetti.BaseChange
open scoped Schemes
variable {X Y Z T : Schemes.Space}

structure Claims : Prop where
  openIso : ∀ {X Y Z T : Schemes.Space} (f : X ⟶ Y) (i : Z ⟶ Y) (j : T ⟶ Y)
    [IsIso (pr₂ f j)], (mark i)ᶜ⊆mark j → DeligneExcision.UniqueAway (map f) (mark i)
  total : ∀ {X Y Z : Schemes.Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (f : X ⟶ Y) (i : Z ⟶ Y) [UniversallyClosed f.left] [IsClosedImmersion i.left],
    DeligneExcision.UniqueAway (map f) (mark i) → ∀ k,IsIso ((integral k).map (toPair f i))
  fibers : ∀ {X Y Z T : Schemes.Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (f : X ⟶ Y) (i : Z ⟶ Y) [UniversallyClosed f.left] [IsClosedImmersion i.left],
    DeligneExcision.UniqueAway (map f) (mark i) → ∀ (p : Y ⟶ T) [LocallyOfFiniteType T.hom]
      (s : Schemes.Point T) (k : ℕ), IsIso ((integral k).map (fiberArrow f i p s)) ∧
    ∀M : DeligneGeometry.Mixed (lattice (pair (fiberMap (f ≫ p) s (pr₁ f i))) k),
      ∃!N:DeligneGeometry.Mixed (lattice (pair (fiberMap p s i)) k),
        N.Maps M (RelativeBetti.pull k (fiberArrow f i p s))

theorem verified : Claims := by
  refine ⟨@unique_away,@separated_iso,?_⟩
  intro _ _ _ _ _ _ _ _ _ _ f i _ _ h p _ s k
  exact ⟨fiber_iso f i h p s k,canonical f i h p s k⟩

end SharpPeriods.DeligneModification
