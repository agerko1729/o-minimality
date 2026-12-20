module

public import PeriodBoundaryCrossings.Rank

@[expose] public section

/-!
# Normal-crossings tests for specified geometric Hodge flags
-/

namespace SharpPeriods.BoundaryCrossings

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## The rank test and the integral cone of residual operators
-/

section d25model

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz)
open RationalEtale (Pt)
variable {R:Type} [CommRing R] [Algebra ℂ R] {n r:ℕ}

open BoundaryFlag (Flags)
open BoundaryDensity (Modules)
open BoundaryPull (Covered)
open BoundaryNearby (C2)
open BoundaryV (Specializable)
open BoundaryCyclic (cover)
open BoundaryConnection (Lowers)
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable [IsDomain R] {l s e:ℕ}[NeZero e]

structure Model (R:Type) [CommRing R] [Algebra ℂ R] [IsDomain R] (n r l:ℕ) extends System R n r where
  flat : toSystem.Flat
  nil : toSystem.Nil
  F : ℤ→Modules R r
  W : Fin (l+1)→Modules R r
  hF : ∀p x, Regular (F p) x
  hW : ∀i x, Regular (W i) x

namespace Model
variable (M:Model R n r l) (x:Pt R) (m:Fin n→ℕ) (k:Fin l→ℤ)
abbrev FS {L:Type}[Field L] (a:R→+*L) := fiber a ∘ M.F
abbrev WS {L:Type}[Field L] (a:R→+*L) := fiber a ∘ M.W
abbrev N := (M.residue x m).vecMulLinear
def Ranks := ∀i p,Regular (M.F p⊔M.W i) x
def Logarithm := ∃!B,Relative (M.N x m) (M.WS x.toRingHom) k B
def Cone := ∀m,M.toSystem.Contact x m→M.Logarithm x m k
def Passes := M.Ranks x ∧ M.Cone x k
variable (p:DiscPoint R)
def Stable := ∀i j,joint (M.F j) (M.W i) (center p).toRingHom=joint (M.F j) (M.W i) (puncture p).toRingHom
theorem stable (h:M.Ranks (center p)) : M.Stable p := by
  intro i j
  exact (test _ _ _ (M.hF _ _) (M.hW _ _)).mpr ((h i j).trans (same _ p (h i j)).symm)
theorem detects [Algebra.Smooth ℂ R] (hm:M.toSystem.Contact x m) :
    M.Ranks x ↔ ∀p,center p=x → M.toSystem.Order m p → M.Stable p :=
  ⟨fun h p he _=>M.stable p (he.symm ▸ h),fun h i j=>
    (all_contacts _ _ _ M.toSystem m hm (M.hF _ _) (M.hW _ _)).mpr
    (fun a ha ho=>ha ▸ h a ha ho i j)⟩

variable (a:R→ₐ[ℂ]K) (A:Sq K s) (F:ℤ→Modules K s) (W:Fin (l+1)→Modules K s)
/-- A change of frame on the punctured curve, prior to taking any specialization. -/
structure Gauge where
  f : Row K s ≃ₗ[K] Row K r
  horizontal : Semiconj f (operator A) (operator (M.matrix a))
  hodge : ∀j,(F j).map f.toLinearMap=M.FS a.toRingHom j
  weights : ∀i,(W i).map f.toLinearMap=M.WS a.toRingHom i

abbrev CoveredGauge (e:ℕ) [NeZero e] :=
  M.Gauge a ((cover e).apply A) ((cover e).space ∘ F) ((cover e).space ∘ W)

theorem single (g:M.Gauge a A F W) : Nonempty (M.CoveredGauge a A F W 1) := by
  unfold CoveredGauge
  rw [BoundaryResidue.apply_one,show (cover 1).space (r:=s)=id from funext BoundaryResidue.space_one,id_comp,id_comp]
  exact ⟨g⟩

def Matches (Q:BoundaryResidue.Frame A e) (u:Row ℂ s≃ₗ[ℂ]Row ℂ r) :=
  (∀v,u (Q.N v)=M.N x m (u v)) ∧
  (∀j,(Q.value (F j)).map u.toLinearMap=M.FS x.toRingHom j) ∧
  (∀i,(Q.value (W i)).map u.toLinearMap=M.WS x.toRingHom i)

def Result (h:Specializable A) :=
  (∃(Q:BoundaryResidue.Frame A e)(u:Row ℂ s≃ₗ[ℂ]Row ℂ r),M.Matches (center p) m A F W Q u) ∧
  Chain (M.N (center p) m) (M.WS (center p).toRingHom) k ∧
  (Covered A F W ↔ M.Stable p) ∧ (C2 h W k ↔ M.Logarithm (center p) m k)
end Model

end d25model

/-!
## The exact disc tests on a logarithmic chart
-/

section d25disk

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
open BoundaryPull (t nz)
open RationalEtale (Pt)
variable {R:Type} [CommRing R] [Algebra ℂ R] {n r:ℕ}

open BoundaryFlag (Flags)
open BoundaryDensity (Modules)
open BoundaryPull (Covered)
open BoundaryNearby (C2)
open BoundaryV (Specializable)
open BoundaryCyclic (cover)
open BoundaryConnection (Lowers)
open AdmissibleWeights (Chain)
open RelativeMonodromy (Relative)
variable [IsDomain R] {l s e:ℕ}[NeZero e]

theorem square (f:Row K r≃ₗ[K]Row K r) : ∃U:Sq K r,∃hu:IsUnit U,right U hu=f := by
  let U:=((Matrix.toLin').symm f.toLinearMap)ᵀ
  have he (x) : x ᵥ* U=f x := by
    unfold U
    rw [vecMul_transpose,←toLin'_apply,LinearEquiv.apply_symm_apply];rfl
  have hu : IsUnit U := vecMul_injective_iff_isUnit.mp (by simpa only [he] using f.injective)
  exact ⟨U,hu,LinearEquiv.ext he⟩

namespace Model
variable (M:Model R n r l) {p:DiscPoint R} {m:Fin n→ℕ} (hm:M.toSystem.Order m p)
  {A:Sq K s} {F:ℤ→Modules K s} {W:Fin (l+1)→Modules K s}
  (g:M.CoveredGauge (puncture p) A F W e) (h:Specializable A)
  (hv:Flags F W) (hw:∀i,Lowers A (W i) (W i)) {k:Fin l→ℤ} (hk:Monotone k)
include hm g hv hw hk in
theorem result : M.Result (e:=e) m k p A F W h := by
  obtain ⟨f,hc,hF,hW⟩ := g
  have he : s=r := by simpa only [Row,Module.finrank_fin_fun] using f.finrank_eq
  subst s
  obtain ⟨U,hu,rfl⟩ := square f
  have ht := horizontal_iff.mpr hc
  obtain ⟨B,hb,hr⟩ := M.toSystem.pull hm
  let Q:BoundaryResidue.Frame A e := ⟨U,hu,B,hr.symm ▸ M.toSystem.nilpotent _ _ M.flat M.nil (M.toSystem.contact _ _ hm),
    hb.symm ▸ ht⟩
  have HH (j) : Q.field (F j)=M.FS (puncture p).toRingHom j := hF j
  have WW (i) : Q.field (W i)=M.WS (puncture p).toRingHom i := hW i
  have hh (j) : Q.value (F j)=M.FS (center p).toRingHom j := by
    rw [BoundaryResidue.Frame.value,HH]
    exact (agrees _ p (M.hF _ _)).symm
  have ww (i) : Q.value (W i)=M.WS (center p).toRingHom i := by
    rw [BoundaryResidue.Frame.value,WW]
    exact (agrees _ p (M.hW _ _)).symm
  have eW : Q.value ∘ W=M.WS (center p).toRingHom := funext ww
  have eN : Q.N=M.N (center p) m := congrArg Matrix.vecMulLinear hr
  have hc' := Q.chain hv hw hk
  refine ⟨⟨Q,LinearEquiv.refl _ _,fun x=>LinearMap.congr_fun eN x,
    fun j=>(Submodule.map_id _).trans (hh j),fun i=>(Submodule.map_id _).trans (ww i)⟩,?_,?_,?_⟩
  · rwa [eW,eN] at hc'
  · rw [Q.first hv]
    refine forall_congr' fun i=>forall_congr' fun j=>?_
    rw [hh,ww,←Q.dim (F j⊓W i),Q.meet,HH,WW]
    rfl
  rw [Q.second h hc',eN,eW]
  rfl

variable [Algebra.Smooth ℂ R] (x:Pt R)
def OnDisc (k:Fin l→ℤ) := ∀p:DiscPoint R,center p=x → ∀m,M.toSystem.Order m p →
  M.Stable p ∧ M.Logarithm x m k

theorem all_discs : M.OnDisc x k ↔ M.Passes x k := by
  constructor
  · intro hd
    refine ⟨?_,fun m hm=>?_⟩
    · let a := fun i=>if x (M.den i)=0 then 1 else 0
      have ha : M.toSystem.Contact x a := by intro i;unfold a;split <;> simp_all
      exact (M.detects x _ ha).mpr (fun p hp hq=>(hd p hp _ hq).1)
    obtain ⟨p,hp,hq⟩ := M.toSystem.realize x m hm
    exact (hd p hp _ hq).2
  rintro ⟨hf,hn⟩ p rfl m hm
  exact ⟨M.stable _ hf,hn _ (M.toSystem.contact _ _ hm)⟩
end Model

end d25disk

/-!
## Normal-crossings tests for specified geometric Hodge flags
-/

section d25cert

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


variable {R:Type}[CommRing R][Algebra ℂ R][IsDomain R]{n r e:ℕ}[NeZero e]
  (M:Model R n r l)

abbrev Matches (p:R→ₐ[ℂ]K) (e:ℕ) [NeZero e] :=
  M.CoveredGauge p (matrix D J a) (flagF T D J a) (flagW T D J a) e
abbrev Result (p:DiscPoint R) (m:Fin n→ℕ) (e:ℕ)[NeZero e] :=
  M.Result (e:=e) m (BoundaryNearby.centers T) p (matrix D J a) (flagF T D J a) (flagW T D J a)
    (BoundaryNearby.regular D J a)

variable {p:DiscPoint R}{m:Fin n→ℕ}(hm:M.toSystem.Order m p) (g:Matches T D J a M (puncture p) e)
include h hm g in
theorem realized : Result T D J a M p m e :=
  M.result hm g (BoundaryNearby.regular D J a) (BoundaryMixed.all_flags T D J h a) (BoundaryConnection.weight T D h J a)
    (BoundaryMixed.centers_mono T)

include h hm g in
theorem criterion : BoundaryNearby.Passes T D J a ↔ M.Stable p ∧ M.Logarithm (center p) m (BoundaryNearby.centers T) :=
  and_congr ((BoundaryNearby.freeness T D h J a).symm.trans (realized T D h J a M hm g).2.2.1)
    (realized T D h J a M hm g).2.2.2

def Claims : Prop :=
  (∀(R:Type)[CommRing R][Algebra ℂ R][Algebra.Smooth ℂ R][IsDomain R](n r:ℕ)(S:System R n r)
    (x:RationalEtale.Pt R)(m:Fin n→ℕ),S.Contact x m →
    (∀q:R,q≠0 → ∃p:DiscPoint R,center p=x ∧ S.Order m p ∧ p q≠0) ∧
    (S.Flat → S.Nil → IsNilpotent (S.residue x m)) ∧
    ∀p:DiscPoint R,center p=x → S.Order m p →
      ∃B:Sq O r,B.map inc=S.matrix (puncture p) ∧ B.map place.residue=S.residue x m) ∧
  (∀(R:Type)[CommRing R][Algebra ℂ R][Algebra.Smooth ℂ R][IsDomain R](n r l:ℕ)(M:Model R n r l)
    (x:RationalEtale.Pt R)(k:Fin l→ℤ),M.OnDisc x k ↔ M.Passes x k) ∧
  ∀(X:Schemes.Space)[Smooth X.hom](P:Pair X)(d:ℤ)(D:PerversePeriods.Realization P d)
    (l:ℕ)(k:ℕ→ℤ)(T:MixedFlags.System P l k),MixedFlags.Accepted T D →
    ∀(J:AlgebraicBundle.Chart D.image.M)(a:J.ring→ₐ[ℂ] K)(R:Type)[CommRing R][Algebra ℂ R][IsDomain R]
    (n r:ℕ)(M:Model R n r l)(p:DiscPoint R)(m:Fin n→ℕ),M.toSystem.Order m p →
    ∀(e:ℕ)[NeZero e],Matches T D J a M (puncture p) e → Result T D J a M p m e ∧
    (BoundaryNearby.Passes T D J a ↔ M.Stable p ∧ M.Logarithm (center p) m (BoundaryNearby.centers T))

theorem verified : Claims :=
  ⟨fun _ _ _ _ _ _ _ S x m hm=>⟨fun _=>S.avoid x m hm,fun hf hn=>S.nilpotent x m hf hn hm,
    fun _ he hp=>he ▸ S.pull hp⟩,fun _ _ _ _ _ _ _ _ M x _=>M.all_discs x,
    fun _ _ _ _ D _ _ T h J a _ _ _ _ _ _ M _ _ hm _ _ g=>
      ⟨realized T D h J a M hm g,criterion T D h J a M hm g⟩⟩

end d25cert

end
end SharpPeriods.BoundaryCrossings
