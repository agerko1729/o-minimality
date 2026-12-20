module

public import PeriodBoundaryResidue.Gauge

@[expose] public section

/-!
# The actual relative Betti system in a variable logarithmic gauge
-/

namespace SharpPeriods.BoundaryResidue

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## Comparison of arbitrary nilpotent frames on the same cover
-/

section d24compare

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryFlag (Flags act)
open BoundaryPull (Nil)
open BoundaryCyclic (cover)
open BoundaryV (Specializable)
open BoundaryConnection (Lowers)
open AdmissibleWeights (Chain)
open BoundaryNearby (Has)
variable {r e l:ℕ} [NeZero e] {A:Sq K r} {F:ℤ→Submodule K (Row K r)}
  {W:Fin (l+1)→Submodule K (Row K r)} {k:Fin l→ℤ}

open BoundaryEigen (Central space L read)
theorem compare {P Q:Submodule O (Row K r)}
    (h:Nil ((cover e).apply A) P) (g:Nil ((cover e).apply A) Q) :
    ∃f:Central P≃ₗ[ℂ]Central Q,(∀x,f (L e h x)=L e g (f x)) ∧
      ∀H:Submodule K (Row K r),∀x,f x∈space e Q H ↔ x∈space e P H := by
  have ht := h.same g
  subst Q
  exact ⟨LinearEquiv.refl _ _,fun _=>rfl,fun _ _=>Iff.rfl⟩

namespace Frame
variable (Q R:Frame A e)
theorem reads (x:Central (domain Q.U)) :
    read Q.unit (L e Q.normalized x)=(e:ℂ)⁻¹ • Q.N (read Q.unit x) :=
  BoundaryEigen.read_L e Q.unit Q.normalized Q.equation x

theorem membership (H:Submodule K (Row K r)) (x:Central (domain Q.U)) :
    read Q.unit x∈Q.value H ↔ x∈space e (domain Q.U) H :=
  BoundaryEigen.read_mem Q.unit _ x

theorem transition : ∃f:Row ℂ r≃ₗ[ℂ]Row ℂ r,
    (∀x,f (Q.N x)=R.N (f x)) ∧ ∀H:Submodule K (Row K r),∀x,f x∈R.value H ↔ x∈Q.value H := by
  obtain ⟨u,hu,hv⟩ := compare Q.normalized R.normalized
  let f := (read Q.unit).symm.trans (u.trans (read R.unit))
  have hf (x) : f (read Q.unit x)=read R.unit (u x) := by simp [f]
  refine ⟨f,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := (read Q.unit).surjective y
    apply smul_right_injective _ (inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne e) : (e:ℂ)≠0))
    change (e:ℂ)⁻¹ • f (Q.N (read Q.unit x))=(e:ℂ)⁻¹ • R.N (f (read Q.unit x))
    rw [←map_smul,←Q.reads,hf,hf,hu,R.reads]
  intro H y
  obtain ⟨x,rfl⟩ := (read Q.unit).surjective y
  rw [hf,R.membership,hv,Q.membership]
end Frame

end d24compare

/-!
## Real monodromy and limiting flags from any nilpotent logarithmic frame
-/

section d24real

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)


open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)


variable (G:Germ J.ring) (Y:Solution D J G c) {e:ℕ} [NeZero e] (Q:Frame (matrix D J G.germ) e)
  (he:0<e)
local notation "A" => matrix D J (Germ.germ G)
theorem analytic (Q:Frame (matrix D J G.germ) e) :
    Nonempty (BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0}) := by
  let I := Ico (0:ℚ) (0+1)
  obtain ⟨W⟩ := BoundaryExtension.exists_unique D J G Y he (BoundaryExtension.Window.left 0)
  let C:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) I := W.default
  have ht := C.equation (BoundaryPull.matches_power he (BoundaryRegular.represents G J.t (J.matrix D.image.F)))
  have hz := identify (B:=regular C.B) (left_closed 0) (by norm_num) C.unit ht C.labels Q.normalized
  exact ⟨C.B,hz,C.deck,C.U,C.rep⟩

def toFrame (C:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0}) : Frame A e :=
  ⟨C.U,C.unit,regular C.B,C.labels.nil,
    C.equation (BoundaryPull.matches_power he (BoundaryRegular.represents G J.t (J.matrix D.image.F)))⟩

theorem compares (C:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0}) :
    ∃f:(Fin J.r→ℂ)≃ₗ[ℂ](Fin J.r→ℂ),(∀x,f (Q.N x)=C.B.vecMulLinear (f x)) ∧
    ∀(B:HodgeWeights.Flag P) x,f x∈limit D J G C B ↔ x∈Q.value (BoundaryMixed.generic D.image J G.germ B) := by
  obtain ⟨f,hf,hg⟩ := Q.transition (toFrame D J G Y he C)
  exact ⟨f,hf,fun B=>hg _⟩

include h in
theorem chain (Q:Frame (matrix D J a) e) :
    AdmissibleWeights.Chain Q.N (Q.value ∘ flagW T D J a) (BoundaryNearby.centers T) :=
  Q.chain (BoundaryMixed.all_flags T D J h a) (BoundaryConnection.weight T D h J a) (BoundaryMixed.centers_mono T)

def Test (Q:Frame (matrix D J a) e) :=
  Q.Ranks (flagF T D J a) (flagW T D J a) ∧
  ∃!M,Relative Q.N (Q.value ∘ flagW T D J a) (BoundaryNearby.centers T) M

include h in
theorem criterion (Q:Frame (matrix D J a) e) : BoundaryNearby.Passes T D J a ↔ Test T D J a Q :=
  and_congr ((BoundaryNearby.freeness T D h J a).symm.trans (Q.first (BoundaryMixed.all_flags T D J h a)))
    (Q.second (BoundaryNearby.regular D J a) (chain T D h J a Q))

end d24real

/-!
## The actual relative Betti system in a variable logarithmic gauge
-/

section d24cert

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)


open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)


open BoundaryTransport (Tube H loop)
variable (G:Tube J.ring c) (Y:Solution D J G.toGerm c) {e:ℕ}[NeZero e] (Q:Frame (matrix D J G.toGerm.germ) e)
  (he:0<e) (C:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z:ℂ}(γ:Path z (z+1))(hγ:upper γ)


def Transport := ∃f:(Fin J.r→ℂ)≃ₗ[ℂ]MixedComparison.V P ((BoundaryTransport.pull D J G Y).p z),
    (∀x,AdmissibleBetti.NC P (loop D J G Y γ hγ) (f x)=(-(Exponential.turn/(e:ℂ))) • f (Q.N x)) ∧
    (∀i x,f x∈BoundaryMixed.weights T ((BoundaryTransport.pull D J G Y).p z) i ↔ x∈Q.value (flagW T D J G.toGerm.germ i)) ∧
    ∀(B:HodgeWeights.Flag P) x,(H D J G Y z).symm (f x)∈limit D J G.toGerm C B ↔
      x∈Q.value (BoundaryMixed.generic D.image J G.toGerm.germ B)

include h in
theorem identifies : Transport T D J G Y Q he C γ hγ := by
  obtain ⟨f,hf,hw⟩ := compares D J G.toGerm Y Q he C
  let v := H D J G Y z
  refine ⟨f.trans v,?_,?_,?_⟩
  · intro x
    change AdmissibleBetti.NC P _ (H D J G Y z (f x))=_ • H D J G Y z (f (Q.N x))
    rw [BoundaryTransport.log D J G Y C,hf,map_smul]
  · intro i x
    exact (BoundaryTransport.fibers D J G Y T h C (γ.source ▸ hγ 0) i (f x)).trans (hw _ x)
  intro B x
  change v.symm (v (f x))∈_ ↔ _
  rw [LinearEquiv.symm_apply_apply]
  exact hw B x

def Claims : Prop :=
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    ∀(J:AlgebraicBundle.Chart D.image.M)(e:ℕ)[NeZero e],
    (∀(a:J.ring→ₐ[ℂ]K)(Q:Frame (matrix D J a) e),
      (BoundaryNearby.Passes T D J a ↔ Test T D J a Q) ∧
      AdmissibleWeights.Chain Q.N (Q.value ∘ flagW T D J a) (BoundaryNearby.centers T) ∧
      ∀p,MapsTo Q.N (Q.value (flagF T D J a (p+1))) (Q.value (flagF T D J a p))) ∧
    ∀(c:ℝ)(G:Tube J.ring c)(Y:Solution D J G.toGerm c)(Q:Frame (matrix D J G.toGerm.germ) e)(he:0<e),
      Nonempty (BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0}) ∧
      ∀(C:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})(z:ℂ)(γ:Path z (z+1))(hγ:upper γ),
        Transport T D J G Y Q he C γ hγ

theorem verified : Claims := fun _ _ _ _ D _ _ T h J _ _=>
  ⟨fun a Q=>⟨criterion T D h J a Q,chain T D h J a Q,
      fun p=>Q.transversality (BoundaryConnection.hodge T D h J a p)⟩,
    fun _ G Y Q he=>⟨analytic D J G.toGerm Y he Q,fun C _ γ hγ=>identifies T D h J G Y Q he C γ hγ⟩⟩

end d24cert

end
end SharpPeriods.BoundaryResidue
