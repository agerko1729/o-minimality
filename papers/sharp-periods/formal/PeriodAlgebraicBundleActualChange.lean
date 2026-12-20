module

public import PeriodAlgebraicBundleActualPull

@[expose] public section

/-! # Cartesian restriction with a specified projection to the ambient scheme -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualChange
open AlgebraicBundleSupportedPull (Step step)
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes LocalPeriods
open scoped Topology Schemes AlgebraicGeometry
open AlgebraicBundleSupportedAtlas
variable {S T U X Y Z W X' Y' : Space}
variable {p:X⟶S} {i:Y⟶X} {q:Z⟶T} {g:W⟶Z} {v:T⟶S}
    {r:X'⟶U} {j:Y'⟶X'} {u:U⟶T}
variable (h:Step p i q g v)
include h in

theorem factor (e:Step p i r j (u≫v)) : ∃b:Step q g r j u,b.proj≫h.proj=e.proj := by
  obtain ⟨b,hb,hb'⟩ := exists_ h.absolute e.proj (r≫u) (by rw [Category.assoc,e.slot])
  obtain ⟨a,ha,ha'⟩ := exists_ h.relative e.rel ((j≫r)≫u) (by rw [Category.assoc,e.mark])
  refine ⟨⟨b,a,?_,?_,?_⟩,hb⟩
  · have k : IsPullback (b.left≫h.proj.left) r.left p.left (u.left≫v.left) := by
      change IsPullback (b≫h.proj).left _ _ _
      rw [hb]
      exact e.absolute
    exact k.of_right (congrArg Over.Hom.left hb') h.absolute
  · have k : IsPullback (a.left≫h.rel.left) (j≫r).left (i≫p).left (u.left≫v.left) := by
      change IsPullback (a≫h.rel).left _ _ _
      rw [ha]
      exact e.relative
    exact k.of_right (congrArg Over.Hom.left ha') h.relative
  apply unique h.absolute
  · rw [Category.assoc,hb,e.pair,Category.assoc,h.pair,←Category.assoc a,ha]
  rw [Category.assoc,hb',Category.assoc,ha',Category.assoc]


end

open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundleSupportedPull (Step step)
open scoped AlgebraicGeometry Schemes Topology
variable {S T X Y:Space} (p:X⟶S) (i:Y⟶X) (u:T⟶S) (A:Patch S) (B:Patch T)

variable (f:A.ring→ₐ[ℂ]B.ring)
abbrev Node := Step (A.projection p) (A.mark p i) (B.projection (pr₂ p u))
    (B.mark (pr₂ p u) (pullMap p u i)) (specMap f)
structure Adapted where
  base : specMap f≫A.enter=B.enter≫u
  node : Node p i u A B f
  total : node.proj≫pr₁ p A.enter=pr₁ (pr₂ p u) B.enter≫pr₁ p u
theorem adapt (h:specMap f≫A.enter=B.enter≫u) : Nonempty (Adapted p i u A B f) := by
  let e := (step p i u).paste (step (pr₂ p u) (pullMap p u i) B.enter)
  have l : ∃e':Step p i (B.projection (pr₂ p u)) (B.mark (pr₂ p u) (pullMap p u i)) (specMap f≫A.enter),
      e'.proj=e.proj := by rw [h];exact ⟨e,rfl⟩
  obtain ⟨a,ha⟩ := l
  obtain ⟨b,hb⟩ := factor (step p i A.enter) a
  exact ⟨⟨h,b,hb.trans ha⟩⟩

end SharpPeriods.AlgebraicBundleActualChange


end

/-! ## Singular homology over the two levels of base change -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualChange
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundleSupportedPull (Step step)
open scoped AlgebraicGeometry Schemes Topology
open Cycles.Transport
namespace Adapted
variable {S T X Y:Space} {p:X⟶S} {i:Y⟶X} {u:T⟶S} {A:Patch S} {B:Patch T}
  {f:A.ring→ₐ[ℂ]B.ring} (h:Adapted p i u A B f) (C:Atlas p i A)

abbrev covered := h.node.covered C.cover
variable (t:B.parameter)
include h in
theorem parameter : A.base (along (specMap f) t)=along u (B.base t) := by
  change (t≫specMap f)≫A.enter=(t≫B.enter)≫u
  rw [Category.assoc,h.base,Category.assoc]

variable [LocallyOfFiniteType T.hom] [LocallyOfFiniteType S.hom]
theorem square : (h.covered C).onPair t ≫ land p i A (along (specMap f) t) (h.parameter t)=
    (land (pr₂ p u) (pullMap p u i) B t rfl) ≫ (Canonical.comparison p i u (B.base t)).hom := by
  apply pair_ext
  ext x
  change Point (fiber (B.projection (pr₂ p u)) t) at x
  apply (fiberHomeo p (along u (B.base t))).injective
  apply Subtype.ext
  change along (inclusion p _) ((land p i A _ (h.parameter t)).hom.right
    (along ((h.covered C).fiberMorphism t) x)) = along (inclusion p _)
    ((Canonical.comparison p i u (B.base t)).hom.hom.right
    ((land (pr₂ p u) (pullMap p u i) B t rfl).hom.right x))
  rw [land_fac]
  have he := (h.covered C).applies t x
  change along (inclusion (A.projection p) _) (along ((h.covered C).fiberMorphism t) x)=
    along h.node.proj (along (inclusion (B.projection (pr₂ p u)) t) x) at he
  rw [he]
  let y := (land (pr₂ p u) (pullMap p u i) B t rfl).hom.right x
  have eq : along (inclusion p _) ((Canonical.comparison p i u (B.base t)).hom.hom.right y)=
    along (pr₁ p u) (along (inclusion (pr₂ p u) (B.base t)) y) := Canonical.point_fac p u (B.base t) y
  refine Eq.trans ?_ eq.symm
  unfold y
  rw [land_fac]
  change (_ ≫ h.node.proj) ≫ pr₁ p A.enter=(_ ≫ pr₁ (pr₂ p u) B.enter) ≫ pr₁ p u
  rw [Category.assoc,h.total,Category.assoc]

theorem pushes (k:ℕ) (x:betti (B.projection (pr₂ p u)) (B.mark (pr₂ p u) (pullMap p u i)) t k) :
    arrive p i A _ (h.parameter t) k ((h.covered C).push t k x)=
      rebase p i k u (B.base t) (compare (pr₂ p u) (pullMap p u i) B t k x) := by
  rw [Canonical.rebase_eq]
  have hh := congrArg (singular k).map (h.square C t)
  rw [Functor.map_comp,Functor.map_comp] at hh
  exact ConcreteCategory.congr_hom hh x
end Adapted

end SharpPeriods.AlgebraicBundleActualChange


end

/-! ## Termwise pullback of completed classes through an algebraic base morphism -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualChange
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundleSupportedPull (Step step)
open scoped AlgebraicGeometry Schemes Topology
open Cycles.Transport
namespace Adapted
variable {S T X Y:Space} {p:X⟶S} {i:Y⟶X} {u:T⟶S} {A:Patch S} {B:Patch T}
  {f:A.ring→ₐ[ℂ]B.ring} (h:Adapted p i u A B f) (C:Atlas p i A)

variable [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
def atlas : Atlas (pr₂ p u) (pullMap p u i) B :=
  letI := locallyFinite (B.projection (pr₂ p u))
  letI := separated (B.projection (pr₂ p u))
  let J := (h.node.cover C.cover).regions (B.mark (pr₂ p u) (pullMap p u i))
  ⟨C.count,h.node.cover C.cover,J,J.layout _⟩
def change (k:ℕ) : C.Classes k →ₛₗ[f.toRingHom] (h.atlas C).Classes k :=
  (h.covered C).change C.regions (h.atlas C).regions

variable [LocallyOfFiniteType T.hom] [LocallyOfFiniteType S.hom] {k:ℕ}
    (s:C.Classes k) (t:B.parameter)
theorem value (x:betti (pr₂ p u) (pullMap p u i) (B.base t) k) :
    (h.atlas C).value (h.change C k s) t x =
      (show LocalPeriods.Dual p i k (along u (B.base t)) from h.parameter t ▸ C.value s (along (specMap f) t))
        (rebase p i k u (B.base t) x) := by
  obtain ⟨y,rfl⟩ := (compare (pr₂ p u) (pullMap p u i) B t k).surjective x
  rw [Atlas.value_eq,←h.pushes C t k y,value_at]
  exact ((h.covered C).periods C.regions (h.atlas C).regions C.layout (h.atlas C).layout s t y).symm
end Adapted

end SharpPeriods.AlgebraicBundleActualChange


end

/-! ## Induced intrinsic local classes and their periods -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualChange
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundleSupportedPull (Step step)
open scoped AlgebraicGeometry Schemes Topology
open LocalClass (Representative Presents values)
variable {S T X Y:Space} {p:X⟶S} {i:Y⟶X} {u:T⟶S}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
  {k:ℕ} (a:Representative p i k) {B:Patch T} [IsOpenImmersion B.enter.left]
  {f:a.patch.ring→ₐ[ℂ]B.ring} (h:Adapted p i u a.patch B f)

def restrict : Representative (pr₂ p u) (pullMap p u i) k :=
  ⟨B,h.atlas a.chart,h.change a.chart k a.z⟩
theorem within : (restrict a h).openSet≤u.left ⁻¹ᵁ a.openSet := by
  rintro _ ⟨y,rfl⟩
  refine ⟨(specMap f).left y,?_⟩
  exact congrArg (fun m:affine B.ring⟶S=>m.left y) h.base

variable [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] {V:S.left.Opens}
    (s:LocalClass.Section p i k V) (hs:Presents s a)
include hs in
theorem periods (x:Point T) (hx:origin x∈(restrict a h).openSet)
    (b:betti (pr₂ p u) (pullMap p u i) x k) :
    values (restrict a h).asSection x b=values s (along u x) (rebase p i k u x b) := by
  have eq : Presents (restrict a h).asSection (restrict a h) := ⟨le_rfl,fun _ _=>rfl⟩
  obtain ⟨t,rfl⟩ := (restrict a h).exists_lift x hx
  change B.parameter at t
  change betti (pr₂ p u) (pullMap p u i) (B.base t) k at b
  have hz := LocalClass.value _ eq t
  have hy := LocalClass.value s hs (along (specMap f) t)
  have hm : (show LocalPeriods.Dual p i k (along u (B.base t)) from
      h.parameter t ▸ a.chart.value a.z (along (specMap f) t))=values s (along u (B.base t)) := by
    apply eq_of_heq
    exact (eqRec_heq (φ:=LocalPeriods.Dual p i k) (h.parameter t) _).trans
      ((heq_of_eq hy.symm).trans (congr_arg_heq (values s) (h.parameter t)))
  exact (LinearMap.congr_fun hz b).trans ((h.value a.chart a.z t b).trans (LinearMap.congr_fun hm _))

end SharpPeriods.AlgebraicBundleActualChange


end

/-! ## Constructing the restricted presentation around any scheme point -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualChange
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundleSupportedPull (Step step)
open scoped AlgebraicGeometry Schemes Topology
open LocalClass (Representative Presents values)
variable {S T X Y:Space} {p:X⟶S} {i:Y⟶X} {u:T⟶S}
  [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
  {k:ℕ} (a:Representative p i k) {B:Patch T} [IsOpenImmersion B.enter.left]
  {f:a.patch.ring→ₐ[ℂ]B.ring} (h:Adapted p i u a.patch B f)

variable [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] {V:S.left.Opens} {W:T.left.Opens}
    (s:LocalClass.Section p i k V) (e:W≤u.left ⁻¹ᵁ V)
include e in
theorem around (x:T.left) (hx:x∈W) :
    ∃ (a:Representative p i k) (_:Presents s a) (B:Patch T) (_:IsOpenImmersion B.enter.left)
    (f:a.patch.ring→ₐ[ℂ]B.ring) (h:Adapted p i u a.patch B f),
      x∈(restrict a h).openSet ∧ (restrict a h).openSet≤W := by
  obtain ⟨a,ha,hs⟩ := LocalClass.neighborhood s ⟨u.left x,e hx⟩
  let O := W ⊓ (u.left ⁻¹ᵁ a.openSet)
  have ho : x∈O := ⟨hx,ha⟩
  obtain ⟨_,⟨R,hR,rfl⟩,hx',he⟩ := T.left.isBasis_affineOpens.exists_subset_of_mem_open ho O.isOpen
  let D := Chart.fromOpen R hR
  have hb : x∈D.support := (Chart.support_open_eq R hR).superset hx'
  obtain ⟨d,_⟩ := hb
  have : Nontrivial D.ring := (show PrimeSpectrum D.ring from d).nontrivial
  let B : Patch T := ⟨D.ring,D.enter⟩
  have hB : IsOpenImmersion B.enter.left := D.opened
  have hi : range B.enter.left ⊆ O := (Chart.support_open_eq R hR).subset.trans he
  have hc : range (B.enter≫u).left ⊆ range a.patch.enter.left := by
    rintro _ ⟨w,rfl⟩
    exact (hi (mem_range_self w)).2
  let t := algebraMapOf (lift a.patch.enter (B.enter≫u) hc)
  obtain ⟨h⟩ := adapt p i u a.patch B t (by rw [show t=algebraMapOf _ from rfl,spec_recover,lift_fac])
  exact ⟨a,hs,B,hB,t,h,(Chart.support_open_eq R hR).superset hx',fun _ hw=>(hi hw).1⟩

end SharpPeriods.AlgebraicBundleActualChange


end

/-! ## Local periods of an unrestricted singular family -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleActualChange
open CategoryTheory AlgebraicGeometry Schemes LocalPeriods
open AlgebraicBundleSupportedPull (Step step)
open scoped AlgebraicGeometry Schemes Topology
open LocalClass (Representative Presents values)

structure Claims : Prop where
  comparison : ∀{S T X Y:Space} {p:X⟶S} {i:Y⟶X} {u:T⟶S}
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    {k:ℕ} (a:Representative p i k) {B:Patch T} [IsOpenImmersion B.enter.left]
    {f:a.patch.ring→ₐ[ℂ]B.ring} (h:Adapted p i u a.patch B f)
    [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] {V:S.left.Opens}
    (s:LocalClass.Section p i k V),Presents s a →∀(x:Point T),origin x∈(restrict a h).openSet →
    ∀b:betti (pr₂ p u) (pullMap p u i) x k,
      values (restrict a h).asSection x b=values s (along u x) (rebase p i k u x b)
  covers : ∀{S T X Y:Space} {p:X⟶S} {i:Y⟶X} {u:T⟶S}
    [LocallyOfFiniteType p.left] [IsSeparated p.left] [IsClosedImmersion i.left]
    {k:ℕ} [LocallyOfFiniteType S.hom] [LocallyOfFiniteType T.hom] {V:S.left.Opens} {W:T.left.Opens}
    (s:LocalClass.Section p i k V), W≤u.left ⁻¹ᵁ V →∀x∈W,
    ∃ (a:Representative p i k) (_:Presents s a) (B:Patch T) (_:IsOpenImmersion B.enter.left)
    (f:a.patch.ring→ₐ[ℂ]B.ring) (h:Adapted p i u a.patch B f),
      x∈(restrict a h).openSet ∧ (restrict a h).openSet≤W
theorem verified : Claims where
  comparison := @periods
  covers := @around

end SharpPeriods.AlgebraicBundleActualChange
