module

public import PeriodDeligneFiniteModification

@[expose] public section

/-! # Comparing the two excision squares -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneModificationTheory
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open DeligneExceptional (pair enlarge projection finite pre preimage integral_iso Unique automatic square bottom pull_comp zero_type onto)
open DeligneGradedPolarization (All)
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

open DeligneFiniteModification (Model Theory)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)
def Respects {X Y:Space} (A:Theory X) (B:Theory Y) (f:Y⟶X) :=
  ∀{M:Mark X} {N:Mark Y} (a:M.Finite) (b:N.Finite) (w:MapsTo (along f) N M) k,
    (A.structureOn a k).Maps (B.structureOn b k) (pull k (arrow f w))

theorem identity {X:Space} (A:Theory X) : Respects A A (𝟙 X) := by
  intro M N a b w k
  have e : N⊆M := fun x hx => Category.comp_id x ▸ w hx
  have t : arrow (𝟙 X) w=enlarge e := by
    apply Cycles.Transport.pair_ext;ext x;exact Category.comp_id x
  rw [t];exact A.enlarges b a e k

variable (f:Y⟶X) (g:P.Y⟶T.Y) (q:g ≫ T.f=P.f ≫ f)
    (s:MapsTo (along f) N M) (d:MapsTo (along f) V.B L.B) (v:Respects T.theory P.theory g)

include q d v in
theorem upper (k:ℕ) :
    (L.totalSpace k).Maps (V.totalSpace k) (pull k (arrow f d)) := by
  have eqn (y:Point P.Y) : along T.f (along g y)=along f (along P.f y) := by
    change (y ≫ g) ≫ T.f=(y ≫ P.f) ≫ f
    rw [Category.assoc,Category.assoc,q]
  have w : MapsTo (along g) (pre P.f V.B) (pre T.f L.B) := by
    intro x hx
    change along T.f (along g x)∈L.B
    rw [eqn]
    exact d hx
  have square : arrow g w ≫ projection T.f L.B=projection P.f V.B ≫ arrow f d := by
    apply Cycles.Transport.pair_ext
    ext x
    exact eqn x
  have t := DeligneTransport.comp _ (T:=V.source k) (L.maps k) (v _ _ w k)
  change (L.totalSpace k).Maps (V.source k)
    ((pull k (arrow g w)).comp (pull k (projection T.f L.B))) at t
  rw [←pull_comp,square,pull_comp] at t
  refine ⟨fun _ h => RationalHodge.integral _ (integral_pull _ _ h),?_,?_⟩
  · intro n
    rw [←(DeligneTransport.reflects _ (V.bijective k).1 (V.maps k) n).1]
    exact t.weight n
  intro p
  rw [←(DeligneTransport.reflects _ (V.bijective k).1 (V.maps k) p).2]
  exact t.hodge p

include q d v in
theorem respecting (k:ℕ) : (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  cases k with
  | zero => exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    have e : enlarge V.larger ≫ arrow f d=arrow f s ≫ enlarge L.larger := by
      apply Cycles.Transport.pair_ext
      rfl
    have t := DeligneTransport.comp _ (upper L V f g q d v (k+1)) (V.projects (k+1))
    rw [show V.push (k+1)=pull (k+1) (enlarge V.larger) from rfl,←pull_comp,e,pull_comp] at t
    exact DeligneEffective.lift _ _ (onto L.total L.larger (Nat.succ_pos k))
      (L.projects (k+1)) (fun _ h => RationalHodge.integral _ (integral_pull _ _ h)) t


end SharpPeriods.DeligneModificationTheory


end

/-! ## Comparison without a specified lift -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneModificationTheory
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open DeligneExceptional (pair enlarge projection finite pre preimage integral_iso Unique automatic square bottom pull_comp zero_type onto)
open DeligneGradedPolarization (All)
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

open DeligneFiniteModification (Model Theory)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)
open DeligneExceptionalMaps (same equal)
theorem refines (W:T.Large M) (h:W.B⊆L.B) (k:ℕ) : L.result k=W.result k :=
  equal (respecting L W (𝟙 X) (𝟙 _) (by simp) (same Subset.rfl) (same h) (identity T.theory) k)

theorem natural (f:Y⟶X) (g:P.Y⟶T.Y) (q:g ≫ T.f=P.f ≫ f)
    (v:Respects T.theory P.theory g) (s:MapsTo (along f) N M) (k:ℕ) :
    (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  let L' : T.Large M := ⟨L.B∪along f '' V.B,L.total.union (V.total.image _),
    L.larger.trans subset_union_left,L.enough.trans subset_union_left⟩
  rw [←refines L' L subset_union_left k]
  exact respecting L' V f g q s (fun x hx => Or.inr ⟨x,hx,rfl⟩) v k

theorem arbitrary [AlgebraicGeometry.IsIntegral P.Y.left] [Smooth P.Y.hom]
    (b:∀g,Respects T.theory P.theory g) (f:Y⟶X)
    (s:MapsTo (along f) N M) (k:ℕ) :
    (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  by_cases h : ∃x,along (P.f≫f) x∉T.E
  · obtain ⟨g,w,_⟩ := DeligneUniqueModification.lifts (P.f≫f) T.fin T.outside h
    exact natural L V f g w (b g) s k
  have t : (range (along f)).Finite := by
    refine (T.fin.union (P.fin.image (along f))).subset ?_
    rintro _ ⟨y,rfl⟩
    by_cases hy : y∈P.E
    · exact Or.inr ⟨y,hy,rfl⟩
    obtain ⟨x,e,_⟩ := P.outside y hy
    left
    exact not_not.mp (fun v => h ⟨x,by rw [along_comp,comp_apply,show along P.f x=y from e]; exact v⟩)
  cases k with
  | zero => exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    refine ⟨fun _ h => RationalHodge.integral _ (integral_pull _ _ h),?_,?_⟩ <;>
      rw [DeligneUniqueModification.finite_image f s L.fin t (k+1) (Nat.succ_pos k)] <;> simp


end SharpPeriods.DeligneModificationTheory


end

/-! ## The map to the absolute source and the weight-zero kernel -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneModificationTheory
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked
open DeligneExceptional (pair enlarge projection finite pre preimage integral_iso Unique automatic square bottom pull_comp zero_type onto)
open DeligneGradedPolarization (All)
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

open DeligneFiniteModification (Model Theory)
variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)
abbrev bare (T:Model X) (M:Mark X) : pair (∅:Mark T.Y)⟶pair M :=
  arrow T.f (mapsTo_empty _ _)

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem factor (k:ℕ) : (pull k (bare T M)).comp (L.push k)=
    (DelignePairWeights.pull (pre T.f L.B) k).comp (L.op k) := by
  unfold Model.Large.push Model.Large.op DelignePairWeights.pull
  rw [←pull_comp,←pull_comp]
  congr 1

abbrev unmarked (T:Model X) (k:ℕ) := T.theory.structureOn finite_empty k

theorem below (k:ℕ) : (L.result k).Maps (unmarked T k) (pull k (bare T M)) := by
  cases k with
  | zero =>
    rw [show unmarked T 0=_ from zero_type _ (T.theory.effective _ 0) (T.theory.zero _)]
    exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    apply DeligneEffective.lift _ _ (onto L.total L.larger (Nat.succ_pos k)) (L.projects _)
      (fun _ h => RationalHodge.integral _ (integral_pull _ _ h))
    rw [factor]
    apply DeligneTransport.comp _ (L.maps _)
    exact T.theory.enlarges finite_empty (preimage T.f L.total) (empty_subset _) (k+1)

include L in
theorem full (k:ℕ) : Function.Surjective (pull (k+1) (bare T M)) := by
  have z : Function.Surjective (DelignePairWeights.pull (pre T.f L.B) (k+1)) :=
    onto (preimage T.f L.total) (empty_subset _) (Nat.succ_pos k)
  have y : Function.Surjective ((pull (k+1) (bare T M)).comp (L.push (k+1))) := by
    rw [factor]
    exact z.comp (L.bijective _).2
  intro x
  obtain ⟨w,h⟩ := y x
  exact ⟨L.push _ w,h⟩

include L in
theorem above (k:ℕ) : Injective (pull (k+2) (bare T M)) := by
  have := DeligneModification.hausdorff T.Y
  have := (preimage T.f L.total).to_subtype
  have e : Injective (DelignePairWeights.pull (pre T.f L.B) (k+2)) :=
    (Local.bijective_pull _ _ (DeligneFiniteMarks.iso (empty_subset (pre T.f L.B)) k)).1
  have v : Injective ((pull (k+2) (bare T M)).comp (L.push (k+2))) := by
    rw [factor]
    exact e.comp (L.bijective _).1
  have x : Function.Surjective (L.push (k+2)) := onto L.total L.larger (by omega)
  intro a b h
  obtain ⟨a,rfl⟩ := x a
  obtain ⟨b,rfl⟩ := x b
  rw [v h]


theorem weight : (L.result 1).W 0 = (pull 1 (bare T M)).ker := by
  have u : Function.Surjective (L.push 1) := onto L.total L.larger Nat.one_pos
  rw [←((L.projects 1).identifies u 0).2,
    ←(DeligneTransport.reflects _ (L.bijective 1).1 (L.maps 1) 0).1,
    show (L.source 1).W 0=(DelignePairWeights.pull (pre T.f L.B) 1).ker from T.theory.weight _,
    ←LinearMap.ker_comp,←factor,LinearMap.ker_comp,Submodule.map_comap_eq_of_surjective u]

structure Claims : Prop where
  maps : ∀(X Y:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (T:Model X) (P:Model Y) (M:Mark X) (N:Mark Y) (L:T.Large M) (V:P.Large N)
    [AlgebraicGeometry.IsIntegral P.Y.left] [Smooth P.Y.hom],
    (∀g,Respects T.theory P.theory g) → ∀(f:Y⟶X) (s:MapsTo (along f) N M) (k:ℕ),
      (L.result k).Maps (V.result k) (pull k (arrow f s))
  comparison : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (T:Model X) (M:Mark X) (L:T.Large M) (k:ℕ),
    (L.result 1).W 0=(pull 1 (bare T M)).ker ∧ Function.Surjective (pull 1 (bare T M)) ∧
    Bijective (pull (k+2) (bare T M)) ∧ (L.result k).Maps (unmarked T k) (pull k (bare T M))
theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ L V _ _ => arbitrary L V,
    fun _ _ _ _ _ _ L k => ⟨weight L,full L 0,⟨above L k,full L (k+1)⟩,below L k⟩⟩
end SharpPeriods.DeligneModificationTheory
