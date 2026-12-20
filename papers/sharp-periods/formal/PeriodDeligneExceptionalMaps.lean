module

public import PeriodDeligneExceptional

@[expose] public section

/-! # Functoriality for two finite modifications with compatible exceptional sets -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptionalMaps
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)

variable (f:Y⟶X) (g:P.Y⟶T.Y) (q:g ≫ T.f=P.f ≫ f)
    (s:MapsTo (along f) N M) (d:MapsTo (along f) V.B L.B)

include q d in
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
  have t := DeligneTransport.comp _ (T:=V.source k) (L.maps k) (DeligneMarked.natural _ _ g w k)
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

include q d in
theorem respecting (k:ℕ) : (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  cases k with
  | zero => exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    have e : enlarge V.larger ≫ arrow f d=arrow f s ≫ enlarge L.larger := by
      apply Cycles.Transport.pair_ext
      rfl
    have t := DeligneTransport.comp _ (upper L V f g q d (k+1)) (V.projects (k+1))
    rw [show V.push (k+1)=pull (k+1) (enlarge V.larger) from rfl,←pull_comp,e,pull_comp] at t
    exact DeligneEffective.lift _ _ (onto L.total L.larger (Nat.succ_pos k))
      (L.projects (k+1)) (fun _ h => RationalHodge.integral _ (integral_pull _ _ h)) t

end SharpPeriods.DeligneExceptionalMaps


end

/-! ## Common enlargement removes all compatibility conditions on finite markings -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptionalMaps
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem same {A B:Mark X} (e:A⊆B) : MapsTo (along (𝟙 X)) A B :=
  fun x hx => (Category.comp_id x).symm ▸ e hx

omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom] in
theorem equal {k:ℕ} {A B:DeligneExceptional.mixed M k}
    (e:A.Maps B (pull k (arrow (𝟙 X) (same (Subset.rfl (s:=M)))))) : A=B := by
  rw [identity] at e
  have v : pull k (𝟙 (pair M))=LinearMap.id := by
    unfold RelativeBetti.pull
    rw [CategoryTheory.Functor.map_id];rfl
  rw [v] at e
  exact Mixed.independent e.weight e.hodge

theorem refines (W:T.Large M) (h:W.B⊆L.B) (k:ℕ) : L.result k=W.result k :=
  equal (respecting L W (𝟙 X) (𝟙 _) (by simp) (same Subset.rfl) (same h) k)

theorem natural (f:Y⟶X) (g:P.Y⟶T.Y) (q:g ≫ T.f=P.f ≫ f) (s:MapsTo (along f) N M) (k:ℕ) :
    (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  let L' : T.Large M := ⟨L.B∪along f '' V.B,L.total.union (V.total.image _),
    L.larger.trans subset_union_left,L.enough.trans subset_union_left⟩
  rw [←refines L' L subset_union_left k]
  exact respecting L' V f g q s (fun x hx => Or.inr ⟨x,hx,rfl⟩) k

theorem independent {S:Model X} (W:S.Large M) (g:S.Y⟶T.Y) (q:g ≫ T.f=S.f) (k:ℕ) :
    L.result k=W.result k :=
  equal (natural L W (𝟙 X) g (by simpa using q) (same Subset.rfl) k)

abbrev intrinsic (T:Model X) (e:M.Finite) (k:ℕ) := (T.union e).result k

theorem determines (T:Model X) (e:M.Finite) (k:ℕ) :
    ∃!U:DeligneExceptional.mixed M k, ∀L:T.Large M,U=L.result k :=
  ⟨intrinsic T e k,fun L => independent _ L (𝟙 _) (by simp) k,fun _ h => h (T.union e)⟩

end SharpPeriods.DeligneExceptionalMaps


end

/-! ## Weight on the singular source by restriction to the unmarked smooth model -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptionalMaps
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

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

abbrev unmarked (T:Model X) (k:ℕ) := DeligneMarked.mixed (X:=T.Y) finite_empty k

theorem below (k:ℕ) : (L.result k).Maps (unmarked T k) (pull k (bare T M)) := by
  let _ := locallyFinite (PureAtlas.structureMap T.Y)
  cases k with
  | zero =>
    rw [show unmarked T 0=_ from marked_zero finite_empty]
    exact DeligneCurveDegrees.simple _ _ _ (fun _ h => integral_pull _ _ h)
  | succ k =>
    apply DeligneEffective.lift _ _ (onto L.total L.larger (Nat.succ_pos k)) (L.projects _)
      (fun _ h => RationalHodge.integral _ (integral_pull _ _ h))
    rw [factor]
    apply DeligneTransport.comp _ (L.maps _)
    have x := DeligneMarked.natural (preimage T.f L.total) (finite_empty (α:=Point T.Y))
      (𝟙 T.Y) (same (empty_subset _)) (k+1)
    have e : arrow (𝟙 T.Y) (same (empty_subset (pre T.f L.B)))=
        DelignePairWeights.forget (pre T.f L.B) := by
      apply Cycles.Transport.pair_ext
      ext y
      exact Category.comp_id y
    rw [e] at x
    exact x

include L in
theorem full (k:ℕ) : Surjective (pull (k+1) (bare T M)) := by
  let _ := locallyFinite (PureAtlas.structureMap T.Y)
  have : IsSeparated T.Y.hom := T.pure.separated
  have z : Surjective (DelignePairWeights.pull (pre T.f L.B) (k+1)) :=
    onto (preimage T.f L.total) (empty_subset _) (Nat.succ_pos k)
  have y : Surjective ((pull (k+1) (bare T M)).comp (L.push (k+1))) := by
    rw [factor]
    exact z.comp (L.bijective _).2
  intro x
  obtain ⟨w,h⟩ := y x
  exact ⟨L.push _ w,h⟩

theorem weights (k:ℕ) (n:ℤ) : (L.result (k+1)).W n=
    if k+1≤n then ⊤ else if k=n then (pull (k+1) (bare T M)).ker else ⊥ := by
  let f := L.push (k+1)
  have u : Surjective f := onto L.total L.larger (Nat.succ_pos k)
  rw [←((L.projects (k+1)).identifies u n).2,
      ←(DeligneTransport.reflects _ (L.bijective _).1 (L.maps _) n).1,
      show (L.source (k+1)).W=DelignePairWeights.W (pre T.f L.B) (k+1) from (present _).weights _,
      DelignePairWeights.W, Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  by_cases a:(k:ℤ)+1≤n
  · rw [ite_eq_left a,ite_eq_left a,Submodule.comap_top,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr u
  rw [ite_eq_right a,ite_eq_right a]
  by_cases b:(k:ℤ)=n
  · rw [ite_eq_left b,ite_eq_left b.symm,←LinearMap.ker_comp,←factor,LinearMap.ker_comp,
        Submodule.map_comap_eq_of_surjective u]
  rw [ite_eq_right b,ite_eq_right (Ne.symm b),Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr (L.bijective _).1,Submodule.map_bot]

end SharpPeriods.DeligneExceptionalMaps


end

/-! ## Agreement with the intrinsic smooth pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneExceptionalMaps
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)

variable [Pure X]
theorem smooth (k:ℕ) : L.result k=DeligneMarked.mixed L.fin k := by
  let _ := locallyFinite (PureAtlas.structureMap T.Y)
  have v := DeligneMarked.natural L.total (preimage T.f L.total) T.f
    (fun _ h => h) k
  have r := DeligneTransport.common _ (L.bijective k).1 (L.maps k) v
  cases k with
  | zero => exact (marked_zero L.fin).symm
  | succ k =>
    have x := DeligneMarked.natural L.total L.fin (𝟙 X) (same L.larger) (k+1)
    have e : arrow (𝟙 X) (same L.larger)=enlarge L.larger := by
      apply Cycles.Transport.pair_ext
      ext y
      exact Category.comp_id y
    rw [e,←r] at x
    exact DeligneEffective.unique _ _ (onto L.total L.larger (Nat.succ_pos k))
      (L.projects (k+1)) x

structure Claims : Prop where
  pullback : ∀{X Y:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {M:Mark X} {N:Mark Y} {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)
    (f:Y⟶X) (g:P.Y⟶T.Y) (_:g ≫ T.f=P.f ≫ f) (s:MapsTo (along f) N M) (k:ℕ),
    (L.result k).Maps (V.result k) (pull k (arrow f s))
  choice : ∀{X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {M:Mark X} {T S:Model X} (L:T.Large M) (W:S.Large M) (g:S.Y⟶T.Y) (_:g ≫ T.f=S.f) (k:ℕ),
    L.result k=W.result k
  recover : ∀{X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [Pure X] {M:Mark X} {T:Model X} (L:T.Large M) (k:ℕ),L.result k=DeligneMarked.mixed L.fin k
  kernel : ∀{X:Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    {M:Mark X} {T:Model X} (L:T.Large M) (k:ℕ),Surjective (pull (k+1) (bare T M)) ∧
    (L.result (k+1)).Maps (unmarked T (k+1)) (pull (k+1) (bare T M)) ∧
    ∀n:ℤ,(L.result (k+1)).W n=if k+1≤n then ⊤ else if k=n then (pull (k+1) (bare T M)).ker else ⊥

theorem verified : Claims :=
  ⟨fun L V f g q s k => natural L V f g q s k,fun L W g q k => independent L W g q k,
    fun L k => smooth L k,fun L k => ⟨full L k,below L (k+1),weights L k⟩⟩

end SharpPeriods.DeligneExceptionalMaps
