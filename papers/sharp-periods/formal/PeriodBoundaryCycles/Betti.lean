module

public import PeriodBoundaryCycles.Phase
public import PeriodBoundaryNearby.Theorem

@[expose] public section

/-!
# Uniform denominator of specialization for geometric systems
-/

namespace SharpPeriods.BoundaryCycles

open Set Function Filter Topology Matrix

set_option autoImplicit false

noncomputable section

/-!
## Identifying specialization with the entire monodromy eigenspace
-/

section d18eig

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

open BoundaryTransport (H loop)
variable (j:ℤ) {z:ℂ} (a':Path z (z+1)) (ha:upper a')
local notation "α" => index e j

open BoundaryNearby (atZero atBetti nil)
open BoundaryConnection (part)

abbrev HSpace := (atZero D J G Y Q j).range
abbrev Z (a:ℚ) := Module.End.eigenspace (part he Y Q).vecMulLinear (phase a)
abbrev ZG (a:ℚ) := Module.End.maxGenEigenspace Y.M.vecMulLinear (phase a)
theorem eigen : HSpace D J G Y Q j ≤ Z D J G Y Q α := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨v,rfl⟩ := (BoundaryFlag.Below _ _).mkQ_surjective x
  apply Module.End.mem_eigenspace_iff.mpr
  let y:BoundaryV.complex Q.lattice := ⟨BoundaryEigen.lift e j v.val,(BoundaryEigen.lift_mem e j (nil D J G Y Q) _).mpr v.prop⟩
  have hv : atZero D J G Y Q j (BoundaryV.gr A α v)=BoundaryLattice.red J.r (BoundaryEigen.frame Q.unit y) := by
    change read Q.unit (into e j (nil D J G Y Q) (BoundaryV.gr _ _ v))=_
    rw [BoundaryEigen.into_apply]
    exact BoundaryEigen.read_apply Q.unit y
  change (part he Y Q).vecMulLinear (atZero D J G Y Q j (BoundaryV.gr A α v))=_ • atZero D J G Y Q j (BoundaryV.gr A α v)
  rw [hv]
  exact rotation_value e j Y Q (BoundaryEigen.frame_apply Q.unit y).symm

omit [NeZero e] in
theorem generalized (a:ℚ) : Z D J G Y Q a ≤ ZG D J G Y a :=
  follows (factors e Y Q).1 (factors e Y Q).2.1 (factors e Y Q).2.2

def chunk (u:Fin J.r→ℂ) := atZero D J G Y Q j (out e j (nil D J G Y Q) ((read Q.unit).symm u))
theorem chunk_mem (u:Fin J.r→ℂ) : chunk D J G Y Q j u ∈ HSpace D J G Y Q j := ⟨_,rfl⟩
theorem recovers (u:Fin J.r→ℂ) : ∑i∈Finset.range e,chunk D J G Y Q (j+i) u = u := by
  have he := BoundaryEigen.reconstruct e j (nil D J G Y Q) ((read Q.unit).symm u)
  exact (map_sum (read Q.unit) _ _).symm.trans ((congrArg (read Q.unit) he).trans ((read Q.unit).apply_symm_apply u))

theorem exact_space : HSpace D J G Y Q j = ZG D J G Y α := by
  apply isolate e _ _ _ ((eigen D J G Y Q j).trans (generalized D J G Y Q α))
  intro u
  refine ⟨fun i=>chunk D J G Y Q (j+i) u,recovers D J G Y Q j u,fun i hi=>?_⟩
  by_cases h0:i=0
  · subst i
    exact Or.inl (by simpa only [Nat.cast_zero,add_zero] using chunk_mem D J G Y Q j u)
  exact Or.inr ⟨_,different e j i (Nat.pos_of_ne_zero h0) hi,
    generalized D J G Y Q _ (eigen D J G Y Q _ (chunk_mem _ _ _ _ _ _ _))⟩

theorem exact_finite : HSpace D J G Y Q j = Z D J G Y Q α :=
  le_antisymm (eigen D J G Y Q j) ((generalized D J G Y Q α).trans (exact_space D J G Y Q j).ge)

end d18eig

/-!
## The geometric eigenspace on nearby cohomology
-/

section d18betti

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

open BoundaryTransport (H loop)
variable (j:ℤ) {z:ℂ} (a':Path z (z+1)) (ha:upper a')
local notation "α" => index e j

open BoundaryNearby (atZero atBetti nil)
open BoundaryConnection (part)

include Q in
theorem absent (a:ℚ) (ha:a∈Ioc 0 1) (hh:¬∃j:ℤ,a=index e j) : ZG D J G Y a=⊥ := by
  symm
  apply isolate e _ _ _ bot_le
  intro u
  refine ⟨fun i=>chunk D J G Y Q (BoundaryEigen.rep e i) u,recovers D J G Y Q (1-e) u,fun i hi=>?_⟩
  right
  let b := index e (BoundaryEigen.rep e i)
  have hg : phase b≠phase a := fun he=>hh ⟨_,separate ha (BoundaryEigen.inside e i hi) he.symm⟩
  exact ⟨phase b,hg,generalized D J G Y Q _ (eigen D J G Y Q _ (chunk_mem _ _ _ _ _ _ _))⟩

abbrev nearby (a:ℚ) := Module.End.maxGenEigenspace (forms P (loop D J G Y a' ha)).toLinearMap
  (Complex.exp (-Exponential.turn*(a:ℂ)))

theorem phase_betti (a:ℚ) :
    (ZG D J G Y a).map (H D J G Y z).toLinearMap=nearby D J G Y a' ha a := by
  rw [nearby,←phase_inv]
  let v := forms P (loop D J G Y a' ha)
  let u := H D J G Y z
  have hh (x) : v.toLinearMap (u (Y.M.vecMulLinear x))=u x :=
    BoundaryTransport.cohomology D.image (BoundaryTransport.pull D J G Y) a' ha x
  exact duality (N:=Y.M.vecMulLinear) (L:=v.toLinearMap) (u:=u) hh (phase_ne a) v.injective

theorem betti : (atBetti (z:=z) D J G Y Q j).range=nearby D J G Y a' ha α := by
  rw [atBetti,LinearMap.range_comp,←phase_betti,←exact_space D J G Y Q j]

def identifies : Gr A α ≃ₗ[ℂ] nearby D J G Y a' ha α :=
  (LinearEquiv.ofInjective (atBetti D J G Y Q j) ((H D J G Y z).injective.comp (BoundaryNearby.injective D J G Y Q j))).trans
    (LinearEquiv.ofEq _ _ (betti D J G Y Q j a' ha))

end d18betti

/-!
## Nearby cohomology as the specialized meromorphic connection
-/

section d18identify

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

variable (G:BoundaryTransport.Tube J.ring c) (Y:Solution D J G.toGerm c)
  {e:ℕ}[NeZero e] {he:0<e} (Q:BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
local notation "A" => matrix D J (Germ.germ (BoundaryTransport.Tube.toGerm G))
local notation "W" => flagW T D J (Germ.germ (BoundaryTransport.Tube.toGerm G))

open BoundaryTransport (H loop)
variable (j:ℤ) {z:ℂ} (a':Path z (z+1)) (ha:upper a')
local notation "α" => index e j

open BoundaryNearby (atZero atBetti nil)
open BoundaryConnection (part)

open BoundaryNearby (WG monodromy centers)
def Identification (a:ℚ) (u:Gr A a≃ₗ[ℂ]nearby D J G Y a' ha a) :=
  (∀v,AdmissibleBetti.NC P (loop D J G Y a' ha) (u v).val =
    (-Exponential.turn) • (u (monodromy D J G.toGerm.germ a v)).val) ∧
  (∀(B:HodgeWeights.Flag P) v,(H D J G Y z).symm (u v).val ∈ limit D J G.toGerm Q B ↔
    v∈induced A a (BoundaryMixed.generic D.image J G.toGerm.germ B)) ∧
  (∀i v,(u v).val ∈ BoundaryMixed.weights T _ i ↔ v∈WG W a i) ∧
  (AdmissibleBetti.C2 (loop D J G Y a' ha) (BoundaryMixed.weights T) (centers T) → ∀p v,
    (u v).val ∈ AdmissibleBetti.MC (loop D J G Y a' ha) (BoundaryMixed.weights T) (centers T) p ↔
       v∈candidate (monodromy D J G.toGerm.germ a) (WG W a) (centers T) p)

include h in
theorem identified : Identification T D J G Y Q a' ha α (identifies D J G Y Q j a' ha) := by
  refine ⟨BoundaryNearby.log D J G Y Q j a' ha,?_,BoundaryNearby.weight_betti T D h J G Y Q j (a'.source ▸ ha 0),
    BoundaryNearby.relative_betti T D h J G Y Q j a' ha⟩
  intro B v
  change (H D J G Y z).symm (H D J G Y z (atZero D J G Y Q j v))∈_ ↔ _
  rw [LinearEquiv.symm_apply_apply]
  exact BoundaryNearby.step D J G Y Q j B v

include h in
theorem comparison (a:ℚ) (hb:a∈Ioc 0 1) :
    ∃u,Identification T D J G Y Q a' ha a u := by
  by_cases hv:∃j:ℤ,a=index e j
  · obtain ⟨j,rfl⟩ := hv
    exact ⟨_,identified T D h J G Y Q j a' ha⟩
  have h1 : Subsingleton (Gr A a) := (BoundaryEigen.gap e (nil D J G Y Q) a).resolve_left hv
  let _ := h1
  have h2 : nearby D J G Y a' ha a=⊥ := by rw [←phase_betti,absent D J G Y Q a hb hv,Submodule.map_bot]
  have han (x:nearby D J G Y a' ha a) : x=0 := Subtype.ext (h2.le x.prop)
  let u:Gr A a≃ₗ[ℂ]nearby D J G Y a' ha a := LinearEquiv.ofBijective 0
    ⟨fun x y _=>Subsingleton.elim x y,fun y=>⟨0,(han y).symm⟩⟩
  have ht (v:Gr A a) : (u v).val=0 := congrArg Subtype.val (han _)
  refine ⟨u,?_,?_,?_,?_⟩
  · intro v;rw [ht,ht,map_zero,smul_zero]
  · intro B v;rw [ht,map_zero,Subsingleton.elim v 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  · intro i v;rw [ht,Subsingleton.elim v 0]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  intro _ p v;rw [ht,Subsingleton.elim v 0]
  exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)

end d18identify

/-!
## Uniform denominator of specialization for geometric systems
-/

section d18uniform

open RelativeBetti.Monodromy RelativeBetti.DiscMonodromy GeometricPeriods AlgebraicGeometry
open scoped Classical Schemes AlgebraicGeometry CurveTest CurveTest.DiscGerm
open BoundaryMixed (flagF flagW matrix Solution limit)
open AlgebraicBundle (Chart)
open BoundaryEigen (read into out spec L space)
open BoundaryV (Specializable N Gr induced index)
open AdmissibleWeights (Chain candidate)
open RelativeMonodromy (Relative)
open CurveTest.DiscGerm (O K)
variable {X:Schemes.Space}[Smooth X.hom]{P:Pair X}{d:ℤ}{l:ℕ}{k:ℕ→ℤ}{c b:ℝ}
  (T:MixedFlags.System P l k)(D:PerversePeriods.Realization P d)(h:MixedFlags.Accepted T D)
  (J:Chart D.image.M)(a:J.ring→ₐ[ℂ] K)

theorem uniform : ∃L:Submodule O (Fin J.r→K),
    BoundaryPull.Nil ((BoundaryPull.power (exponent J.r) (positive J.r)).apply (matrix D J a)) L := by
  obtain ⟨G,rfl⟩ := models a
  obtain ⟨c,hw,⟨Y⟩⟩ := ((CurveTest.small G.analytic).and (BoundaryRegular.solutions G J.t (J.matrix D.image.F))).exists
  let A:BoundaryTransport.Tube J.ring c := ⟨G,hw⟩
  have hb := BoundaryTransport.uniform_bound D J A Y
  obtain ⟨Q⟩ := BoundaryRegular.unipotent G (BoundaryMixed.rational D J) Y (positive J.r) ⟨J.r,hb⟩
  exact ⟨_,BoundaryMixed.normal D J G Q⟩

def Indices := ∀i:Fin (exponent J.r),
    BoundaryNearby.Graded T D J a (index (exponent J.r) (BoundaryEigen.rep (exponent J.r) i))

include h in
theorem indices : BoundaryNearby.Passes T D J a ↔ Indices T D J a := by
  let _ : NeZero (exponent J.r) := ⟨(positive J.r).ne'⟩
  exact BoundaryNearby.finite T D h J a (uniform D J a).choose_spec

end d18uniform

end
end SharpPeriods.BoundaryCycles
