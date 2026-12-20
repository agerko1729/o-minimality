module

public import PeriodDeligneFiniteSection

@[expose] public section

/-! # The unique lift of an ordinary scheme map -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUniqueModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)

variable [Smooth Z.hom] [AlgebraicGeometry.IsIntegral Z.left] (f:Z⟶X)
omit [CompactSpace X.left] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
    [CompactSpace Y.left] [IsSeparated Y.hom] in
theorem lifts {g:Y⟶X} [IsFinite g.left] (u:M.Finite) (v:Unique g M)
    (h:∃x,along f x∉M) : ∃!z:Z⟶Y,z≫g=f := by
  let U : Set X.left := (origin '' M)ᶜ
  have o : IsOpen U := by
    rw [show U=(⋃x∈M,{origin x})ᶜ from congrArg (·ᶜ) (image_eq_iUnion _ _)]
    exact (u.isClosed_biUnion (fun x _ => origin_closed x)).isOpen_compl
  have a : DeligneFiniteSection.Single g U := fun x hx => v x (fun w => hx ⟨x,w,rfl⟩)
  have b := o.preimage f.left.continuous
  have r : (f.left ⁻¹' U).Nonempty := by
    obtain ⟨t,ht⟩ := h
    refine ⟨origin t,fun ⟨x,hx,e⟩ => ?_⟩
    exact ht ((show x=along f t from origin_injective e) ▸ hx)
  have : IsFinite (pr₂ g f).left := inferInstanceAs (IsFinite (Limits.pullback.snd g.left f.left))
  obtain ⟨d,e,j⟩ := DeligneFiniteSection.global (pr₂ g f) _ b (b.dense r) (a.change f)
  refine ⟨d≫pr₁ g f,?_,fun z w => ?_⟩
  · change (d≫pr₁ g f)≫g=f
    rw [Category.assoc,Schemes.square,←Category.assoc,e,Category.id_comp]
  let t := Schemes.join g f z (𝟙 Z) (w.trans (Category.id_comp f).symm)
  rw [←j t (join_snd ..),show t≫pr₁ g f=z from join_fst ..]

end SharpPeriods.DeligneUniqueModification


end

/-! ## Zero pullback under a finite image -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUniqueModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)
omit [LocallyOfFiniteType X.hom] [CompactSpace X.left] [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom] in
theorem finite_image (f:Y⟶X) (s:MapsTo (along f) N M) (u:M.Finite)
    (v:(range (along f)).Finite) (k:ℕ) (hk:0<k) : pull k (arrow f s)=0 := by
  let D : Mark X := M∪range (along f)
  have r : M⊆D := subset_union_left
  have d : MapsTo (along f) (univ:Mark Y) D := fun x _ => Or.inr (mem_range_self x)
  have e : enlarge (subset_univ N) ≫ arrow f d=arrow f s ≫ enlarge r := by
    apply Cycles.Transport.pair_ext
    rfl
  ext x : 1
  obtain ⟨y,rfl⟩ := onto (u.union v) r hk x
  rw [←LinearMap.comp_apply,←pull_comp,←e,pull_comp,LinearMap.comp_apply,
    DeligneCurveDegrees.every k (pull k (arrow f d) y),map_zero,LinearMap.zero_apply]
end SharpPeriods.DeligneUniqueModification


end

/-! ## Naturality independent of a choice of smooth lift -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUniqueModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)
theorem natural [AlgebraicGeometry.IsIntegral P.Y.left] (f:Y⟶X)
    (s:MapsTo (along f) N M) (k:ℕ) :
    (L.result k).Maps (V.result k) (pull k (arrow f s)) := by
  have : Smooth P.Y.hom := P.pure.smooth
  by_cases h : ∃x,along (P.f≫f) x∉T.E
  · obtain ⟨g,w,_⟩ := lifts (P.f≫f) T.fin T.outside h
    exact DeligneExceptionalMaps.natural L V f g w s k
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
      rw [finite_image f s L.fin t (k+1) (Nat.succ_pos k)] <;> simp

theorem independent {S:Model X} [AlgebraicGeometry.IsIntegral S.Y.left]
    (W:S.Large M) (k:ℕ) : L.result k=W.result k :=
  DeligneExceptionalMaps.equal (natural L W (𝟙 X) (DeligneExceptionalMaps.same Subset.rfl) k)
end SharpPeriods.DeligneUniqueModification


end

/-! ## Comparison for different modifications of the same pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneUniqueModification
open CategoryTheory AlgebraicGeometry Topology Schemes RelativeBetti DeligneGeometry
open DeligneTerms DeligneEffective DeligneMarked DeligneExceptional
open scoped Schemes
variable {X Y Z W:Space} {M:Mark X} {N:Mark Y}

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    {T:Model X} {P:Model Y} (L:T.Large M) (V:P.Large N)
structure Claims : Prop where
  lift : ∀(X Y Z:Space) [LocallyOfFiniteType X.hom] [Smooth Z.hom]
    [AlgebraicGeometry.IsIntegral Z.left] (f:Z⟶X) (g:Y⟶X) [IsFinite g.left]
    (M:Mark X), M.Finite → Unique g M → (∃x,along f x∉M) → ∃!z:Z⟶Y,z≫g=f
  functorial : ∀(X Y:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] [IsSeparated Y.hom]
    (T:Model X) (P:Model Y) [AlgebraicGeometry.IsIntegral P.Y.left]
    (M:Mark X) (N:Mark Y) (L:T.Large M) (V:P.Large N)
    (f:Y⟶X) (s:MapsTo (along f) N M) (k:ℕ),
    (L.result k).Maps (V.result k) (pull k (arrow f s))
  independent : ∀(X:Space) [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsSeparated X.hom]
    (T S:Model X) [AlgebraicGeometry.IsIntegral S.Y.left] (M:Mark X) (L:T.Large M)
    (W:S.Large M) (k:ℕ), L.result k=W.result k

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ f _ _ _ => lifts f,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ L V => natural L V,
    fun _ _ _ _ _ _ _ _ L W => independent L W⟩
end SharpPeriods.DeligneUniqueModification
