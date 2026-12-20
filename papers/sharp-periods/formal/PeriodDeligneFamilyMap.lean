module

public import PeriodDeligneProjectiveCurves
public import PeriodDeligneSubquotient
public import PeriodBoundaryPinching.Maps

@[expose] public section

/-! # Mixed structures on original and restricted fibers of scheme pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilyMap
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

open DeligneGeometry (Mixed)
open DeligneStrata (Structure)
variable (K)
structure Family where
  X : Space
  Y : Space
  [finite : LocallyOfFiniteType X.hom]
  [compact : CompactSpace X.left]
  p : X⟶affine K
  i : Y⟶X
  [closed : IsClosedImmersion i.left]
attribute [instance] Family.finite Family.compact Family.closed
variable {K}
namespace Family
variable (A:Family K)
abbrev family := RelativeBetti.family A.p A.i
abbrev top (x:K→ₐ[ℂ]ℂ) := DeligneFiberModels.XAt A.p x
abbrev mark (x:K→ₐ[ℂ]ℂ) := DeligneProjectiveVariation.marking A.p A.i x
abbrev pair (x:K→ₐ[ℂ]ℂ) := actual A.p A.i (specMap x)
abbrev H (k:ℕ) (x:K→ₐ[ℂ]ℂ) := RelativeBetti.Cohomology (A.pair x) k
abbrev MixedAt (k:ℕ) := ∀x:K→ₐ[ℂ]ℂ,Mixed (RelativeBetti.lattice (A.pair x) k)
abbrev fibered (k:ℕ) [DeligneFamilies.PureAt A.p A.i] : A.MixedAt k :=
  fun x => DeligneProjectiveVariation.intrinsic A.p A.i x k
abbrev supports := Supports A.p A.i
variable {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (k:ℕ)
abbrev into := change A.p A.i k g h
abbrev transfer := DeligneRealizations.pull A.p A.i k g
def mixed (M:A.MixedAt k) : Structure (A.into g h k) :=
  fun s => DeligneTransport.identify (A.transfer g k s).symm (M (DeligneRealizations.original g s))
    (DeligneTransport.back _ (DeligneStrata.integral A.p A.i k g h s))
theorem forwards (M:A.MixedAt k) (s:Point (affine L)) :
    (M (DeligneRealizations.original g s)).Maps (A.mixed g h k M s) (A.transfer g k s).toLinearMap :=
  DeligneTransport.inverse (A.transfer g k s).symm _
    (RationalHodge.agrees_fractions _ (DeligneTransport.back _ (DeligneStrata.integral A.p A.i k g h s))) _
theorem backwards (M:A.MixedAt k) (s:Point (affine L)) :
    (A.mixed g h k M s).Maps (M (DeligneRealizations.original g s)) (A.transfer g k s).symm.toLinearMap :=
  DeligneTransport.identifies ..
theorem agrees [DeligneFamilies.PureAt A.p A.i] :
    A.mixed g h k (A.fibered k)=DeligneStrata.mixed A.p A.i k g h := rfl
end Family

end SharpPeriods.DeligneFamilyMap


end

/-! ## Transport along a rebased arrow of pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilyMap
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {A B:Family K} {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left)) (k:ℕ)
open DeligneRealizations (original)

abbrev Arrow (A B:Family K) := BoundaryPinching.Arrow A.family B.family
variable (f:Arrow A B)
abbrev field (x:K→ₐ[ℂ]ℂ) : B.H k x→ₗ[ℂ]A.H k x := RelativeBetti.pull k (f.pair (specMap x))
abbrev lin (A:Family K) (s:Point (affine L)) := GeometricStrata.lin A.p A.i k g s
def arrow : BoundaryProjection.Map (B.into g v k) (A.into g h k) where
  cycle s := (lin g k B s).symm.toLinearMap.comp ((f.push k (along g s)).comp (lin g k A s).toLinearMap)
  along {x y} γ {a b} t := by
    have r := (Schemes.base_travels A.p A.i k g γ a b).mp t
    apply (Schemes.base_travels B.p B.i k g γ _ _).mpr
    change B.family.Travels k _ (lin g k B x ((lin g k B x).symm _)) (lin g k B y ((lin g k B y).symm _))
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
    exact f.travels _ _ r

end SharpPeriods.DeligneFamilyMap


end

/-! ## Preservation of the mixed structures under rebasing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilyMap
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {A B:Family K} {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left)) (k:ℕ)
open DeligneRealizations (original)

variable (f:Arrow A B)
omit [Algebra.FiniteType ℂ K] in
theorem moves {x y:Point (affine K)} (p:x=y) (u:betti A.p A.i y k) :
    (move B.p B.i k p).symm (f.push k y u)=f.push k x ((move A.p A.i k p).symm u) := by
  subst y;rfl

theorem commutes (s:Point (affine L)) (w:B.H k (original g s)) :
    (arrow g h v k f).field s (B.transfer g k s w)=A.transfer g k s (field k f (original g s) w) := by
  apply LinearMap.ext
  intro c
  let p : specMap (original g s)=along g s := DeligneImages.same (DeligneRealizations.equality g) s
  change w ((move B.p B.i k p).symm (lin g k B s ((lin g k B s).symm (f.push k _ (lin g k A s c))))) =
    w (f.push k _ ((move A.p A.i k p).symm (lin g k A s c)))
  erw [LinearEquiv.apply_symm_apply,moves]

theorem formula (s:Point (affine L)) :
    (arrow g h v k f).field s=(A.transfer g k s).toLinearMap.comp
      ((field k f (original g s)).comp (B.transfer g k s).symm.toLinearMap) := by
  apply LinearMap.ext
  intro a
  obtain ⟨b,rfl⟩ := (B.transfer g k s).surjective a
  change _=A.transfer g k s (field k f _ ((B.transfer g k s).symm (B.transfer g k s b)))
  rw [LinearEquiv.symm_apply_apply]
  exact commutes g h v k f s b
theorem onto (u:∀x,Surjective (field k f x)) : (arrow g h v k f).Onto := by
  intro s a
  obtain ⟨a,rfl⟩ := (A.transfer g k s).surjective a
  obtain ⟨b,rfl⟩ := u (original g s) a
  exact ⟨B.transfer g k s b,commutes g h v k f s b⟩
theorem into (u:∀x,Injective (field k f x)) : DeligneInjection.Into (arrow g h v k f) := by
  intro s b c e
  obtain ⟨b,rfl⟩ := (B.transfer g k s).surjective b
  obtain ⟨c,rfl⟩ := (B.transfer g k s).surjective c
  have z := (commutes g h v k f s b).symm.trans (e.trans (commutes g h v k f s c))
  exact congrArg _ (u _ ((A.transfer g k s).injective z))
abbrev Maps (M:B.MixedAt k) (N:A.MixedAt k) := ∀x,(M x).Maps (N x) (field k f x)
theorem maps {M:B.MixedAt k} {N:A.MixedAt k} (q:Maps k f M N) :
    DeligneDescentFlags.Maps (arrow g h v k f) (B.mixed g v k M) (A.mixed g h k N) := by
  intro s
  rw [formula]
  exact DeligneTransport.comp _ (DeligneTransport.comp _ (B.backwards g v k M s) (q _)) (A.forwards g h k N s)

end SharpPeriods.DeligneFamilyMap


end

/-! ## Whole-stratum transfer of realizability and admissibility -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneFamilyMap
open CategoryTheory AlgebraicGeometry Schemes
open GeometricStrata RelativeBetti.Geometric
open scoped Schemes AlgebraicGeometry
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]

variable {A B:Family K} {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left)) (k:ℕ)
open DeligneRealizations (original)

variable (f:Arrow A B) {M:B.MixedAt k} {N:A.MixedAt k} (q:Maps k f M N)
open DeligneSubquotient (Has Both)
def Result (D:Family K) (k:ℕ) (c:D.supports (range g.left)) (M:D.MixedAt k) (a:Bool) (d l:ℕ) : Prop :=
  if a then Both (D.mixed g c k M) d l else Has (D.mixed g c k M) d l

include q in
theorem quotient (z:∀x,Surjective (field k f x)) {a d l} :
    Result g B k v M a d l → Result g A k h N a d l := by
  have r : DeligneDescentFlags.Quotient (arrow g h v k f) (B.mixed g v k M) (A.mixed g h k N) :=
    ⟨onto g h v k f z,maps g h v k f q⟩
  cases a
  · exact DeligneSubquotient.quotient r le_rfl
  exact DeligneSubquotient.quotientBoth r le_rfl
include q in
theorem sub (z:∀x,Injective (field k f x)) {a d l} :
    Result g A k h N a d l → Result g B k v M a d l := by
  have r : DeligneSubflags.Sub (arrow g h v k f) (B.mixed g v k M) (A.mixed g h k N) :=
    ⟨into g h v k f z,maps g h v k f q⟩
  cases a
  · exact DeligneSubquotient.sub r le_rfl
  exact DeligneSubquotient.subBoth r le_rfl

structure Claims : Prop where
  results : ∀{K:Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {A B:Family K} {L:Type} [CommRing L] [Algebra ℂ L] [Algebra.Smooth ℂ L] [Smooth (affine L).hom]
    (g:affine L⟶affine K) (h:A.supports (range g.left)) (v:B.supports (range g.left)) (k:ℕ)
    (f:Arrow A B) {M:B.MixedAt k} {N:A.MixedAt k}, Maps k f M N → ∀a d l,
      ((∀x,Surjective (field k f x)) → Result g B k v M a d l → Result g A k h N a d l) ∧
      ((∀x,Injective (field k f x)) → Result g A k h N a d l → Result g B k v M a d l)
theorem verified : Claims := ⟨fun g h v k f _ _ q _ _ _ => ⟨fun u => quotient g h v k f q u,fun t => sub g h v k f q t⟩⟩
end SharpPeriods.DeligneFamilyMap
