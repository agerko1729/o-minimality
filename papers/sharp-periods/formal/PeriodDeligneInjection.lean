module

public import PeriodDeligneDescentFlags

@[expose] public section

/-! # Ranks of inverse images of algebraic flags -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneInjection
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

variable {a b:ℤ} (D:PerversePeriods.Realization P a) (E:PerversePeriods.Realization Q b)

abbrev Into := ∀x,Injective (f.field x)
abbrev pre (W:Flag Q) : Flag P := fun x => (W x).comap (f.field x)
abbrev full := f.sub ⊤
variable (i:Into f) (s:HodgeFlags.Step D.image ⊤) (W:Flag Q)
theorem projects : f.sub (pre f W)=full f⊓W := by
  funext x
  change Submodule.map _ (Submodule.comap _ _)=(⊤:Submodule ℂ (V P x)).map _ ⊓ _
  rw [Submodule.map_top,Submodule.map_comap_eq]
include i s in
theorem image : HodgeFlags.Step E.image (full f) :=
  f.independent D E s (fun x => by rw [LinearMap.ker_eq_bot.mpr (i x)];exact disjoint_bot_left)
include i in
theorem rank (x:Schemes.Point S) : MixedFlags.rank (full f⊓W) x=MixedFlags.rank (pre f W) x := by
  rw [←projects]
  change Module.finrank ℂ ((pre f W x).map (f.field x))=_
  rw [←LinearMap.range_domRestrict]
  exact LinearMap.finrank_range_of_inj ((i x).comp Subtype.val_injective)
include i s in
theorem upper (w:HodgeFlags.Step E.image W) (x:Schemes.Point S) :
    ∀ᶠ y in MixedFlags.near x,MixedFlags.rank (pre f W) y ≤ MixedFlags.rank (pre f W) x := by
  filter_upwards [MixedFlags.upper E.image _ _ (image f D E i s) w x] with y hy
  rwa [rank f i,rank f i] at hy

include i s in
theorem step (w:HodgeFlags.Step E.image W) (c:MixedFlags.Constant (pre f W)) : HodgeFlags.Step D.image (pre f W) := by
  have v : MixedFlags.Constant (full f⊓W) := by simpa only [MixedFlags.Constant,rank f i] using c
  have a := image f D E i s
  have t := MixedFlags.generated E.image _ (MixedFlags.steps E.image _ _ a w v).2
  obtain ⟨m,⟨k,_⟩,_⟩ := f.algebraic D E
  apply MixedFlags.algebraic _ _ _ c
  intro x U hx z hz
  obtain ⟨C,g,hC,r⟩ := DeligneMorphism.lifts f D.image E.image m k _ (MixedFlags.generated _ _ s)
    (MixedFlags.locally_constant _ _ a) U x hx
  obtain ⟨u,hu,e⟩ := t x C hC (f.field x z) ⟨⟨z,Submodule.mem_top,rfl⟩,hz⟩
  have b : u∈DeligneMorphism.sub D.image E.image m ⊤ C.val := r.le (MixedFlags.shift E.image _ _ inf_le_left hu)
  obtain ⟨y,_,rfl⟩ := b
  have q : y∈sections D.image (pre f W) C.val := by
    apply (MixedFlags.mem D.image _).mpr
    intro v hv
    change f.field v (read D.image v hv y)∈W v
    exact (k _ v hv y) ▸ ((MixedFlags.mem E.image _).mp hu v hv).2
  obtain ⟨b,hb,q⟩ := MixedFlags.global D.image _ U hx hC q
  exact ⟨b,hb,q.trans (i x ((k _ x hC y).symm.trans e))⟩

end SharpPeriods.DeligneInjection


end

/-! ## Transversality through the inverse image of an algebraic subbundle -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneInjection
open CategoryTheory AlgebraicGeometry Filter AlgebraicBundle GeometricPeriods HodgeBundles
open MixedComparison (V)
open HodgeWeights (Flag)
open MixedFlags (read sections)
open scoped Schemes AlgebraicGeometry Topology
variable {S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
  (f:BoundaryProjection.Map P Q)

variable {a b:ℤ} (D:PerversePeriods.Realization P a) (E:PerversePeriods.Realization Q b)

variable (W T:Flag Q)
theorem parallel (u:DeligneMorphism.Parallel W) : DeligneMorphism.Parallel (pre f W) := by
  intro x a ha
  exact u x (fun y => f.field y (a y)) (f.germs a ha)

theorem transverse (w:HodgeFlags.Step E.image W) (t:HodgeFlags.Step E.image T)
    (j:W≤T) (r:HodgeFlags.Transverse E.image W T)
    (u:HodgeFlags.Step D.image (pre f W)) (v:HodgeFlags.Step D.image (pre f T)) :
    HodgeFlags.Transverse D.image (pre f W) (pre f T) := by
  obtain ⟨m,⟨s,p⟩,_⟩ := f.algebraic D E
  have α := HodgeFlags.realizes E.image W w
  have β := HodgeFlags.realizes E.image T t
  have q := HodgeFlags.lowers E.image W T _ _ r α β
  have l := HodgeFlags.realizes D.image _ u
  have k := HodgeFlags.realizes D.image _ v
  apply HodgeFlags.transverse D.image _ _ _ _ l k (fun x => Submodule.comap_mono (j x))
  intro U δ z
  let c := Map.app (HodgeFlags.part D.image _ u).i U.val z
  have a : c∈sections D.image (pre f W) U.val := by
    rw [sections,←HodgeWeights.sections D.image _ l]
    exact ⟨_,rfl⟩
  have b : m.app U.val c∈sections E.image W U.val := by
    refine (MixedFlags.mem _ _).mpr fun x hx => ?_
    rw [s _ x hx c]
    exact (MixedFlags.mem _ _).mp a x hx
  have d : (E.image.F.affine U).apply δ (m.app U.val c)∈sections E.image T U.val := by
    rw [sections,←HodgeWeights.sections E.image _ α] at b
    rw [sections,←HodgeWeights.sections E.image _ β]
    obtain ⟨y,hy⟩ := b
    rw [←hy]
    exact q U δ y
  change (D.image.F.affine U).apply δ c∈_
  rw [HodgeWeights.sections D.image _ k]
  refine (MixedFlags.mem _ _).mpr fun x hx => ?_
  have e := (MixedFlags.mem _ _).mp d x hx
  rw [p,s] at e
  exact e

structure Claims : Prop where
  comap : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
    (f:BoundaryProjection.Map P Q) {a b:ℤ} (D:PerversePeriods.Realization P a) (E:PerversePeriods.Realization Q b)
    (W:Flag Q),Into f → HodgeFlags.Step D.image ⊤ → HodgeFlags.Step E.image W →
    MixedFlags.Constant (pre f W) → HodgeFlags.Step D.image (pre f W)
  transverse : ∀{S:Schemes.Space} [Smooth S.hom] {P Q:Pair S}
    (f:BoundaryProjection.Map P Q) {a b:ℤ} (D:PerversePeriods.Realization P a) (E:PerversePeriods.Realization Q b)
    (W T:Flag Q),HodgeFlags.Step E.image W → HodgeFlags.Step E.image T → W≤T → HodgeFlags.Transverse E.image W T →
    HodgeFlags.Step D.image (pre f W) → HodgeFlags.Step D.image (pre f T) → HodgeFlags.Transverse D.image (pre f W) (pre f T)
theorem verified : Claims := ⟨fun f _ _ D E W i s => step f D E i s W,@transverse⟩
end SharpPeriods.DeligneInjection
