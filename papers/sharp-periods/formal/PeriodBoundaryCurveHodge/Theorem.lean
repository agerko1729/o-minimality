module

public import PeriodBoundaryCurveHodge.Line

@[expose] public section

/-!
# Exact equality with Deligne's compactification and modification filtrations
-/

namespace SharpPeriods.BoundaryCurveHodge

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## All curve mixed structures pass the marking and line-probe tests
-/

section d77probe

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap Point along)
open DeligneKummer (Poles Marks)
open DeligneLineBetti (distinct)
open DeligneNormalizedLine (homeomorph)
open PurePunctured (Compactification)
open DeligneMarked (Mark)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Curves Small)
open DeligneDimensionOne (Curve)
open DeligneGeometry (Mixed)
open BoundaryCanonical (Probe)
open DeligneLineHodge (W₀ F₁)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryDeligne (Functorial Structure)
open BoundaryRelative (Ready Closed)
open DeligneCurves (mixed)
open BoundaryCanonical (forget)
variable {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]
  {V D:Mark (affine R)} (c:Curves (affine R)) (t:Algebraic V)

theorem probe (P:Probe R)(e:P.Hits V):(mixed c t 1).Maps (BoundaryDeligne.line P) (pull 1 (P.arrow e)):=by
  have p:MapsTo (along (specMap P.f)) (locus P.M) V:=by
    rintro _ ⟨z,hz,rfl⟩
    exact e hz
  let f:=DeligneMarked.arrow (specMap P.f) p
  let u:=iso P.M
  have h:u.hom≫f=P.arrow e:=by apply Cycles.Transport.pair_ext;ext;rfl
  have w:(mixed c t 1).Maps (actual P.M) (pull 1 f):=DeligneCurves.maps _ _ _ _ _ _ _
  have a:=line P.M
  have j (y:BoundaryCanonical.Vec V):pull 1 (P.arrow e) y=pull 1 u.hom (pull 1 f y):=
    (congrArg (fun b=>pull 1 b y) h.symm).trans (BettiModel.compound _ _ _ _)
  refine ⟨fun _ hy=>RationalHodge.integral _ (integral_pull 1 _ hy),fun i y hy=>?_,fun i y hy=>?_⟩
  · change pull 1 (P.arrow e) y∈(BoundaryDeligne.line P).W i
    rw [j]
    exact a.weight i (w.weight i hy)
  change pull 1 (P.arrow e) y∈(BoundaryDeligne.line P).F i
  rw [j]
  exact a.hodge i (w.hodge i hy)

theorem forgets (v:Algebraic D)(h:V⊆D):(mixed c v 1).Maps (mixed c t 1) (forget h):=by
  have a:MapsTo (along (𝟙 (affine R))) V D:=fun x hx=>by change x≫𝟙 _ ∈D;rw [Category.comp_id];exact h hx
  have b:=DeligneCurves.maps c v c t _ a 1
  have p:DeligneMarked.arrow _ a=DeligneFiniteMarks.arrow h:=by
    apply Cycles.Transport.pair_ext
    ext x
    exact Category.comp_id x
  rw [p] at b
  exact b

theorem functorial:Functorial (mixed c t 1):=by
  intro N g h
  have k:=t.union (DeligneClosedSupports.finite g)
  have l:V∪(N\V)=N:=by
    ext z
    by_cases a:z∈V
    · simp [a,h a]
    simp [a]
  rw [l] at k
  exact ⟨mixed c k 1,forgets c t k h,probe c k⟩

theorem algebraic (h:Closed V):Algebraic V:=by
  obtain ⟨I,rfl⟩:=h
  exact DeligneClosedSupports.immersion (Schemes.cut I)

theorem identifies (b:Closed V)(s:Ready V):mixed c t 1=s.mixed:=
  BoundaryDeligne.identifies b _ (functorial c t) s

end d77probe

/-!
## The rational component test bounds the actual scheme dimension
-/

section d77dim

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap Point along)
open DeligneKummer (Poles Marks)
open DeligneLineBetti (distinct)
open DeligneNormalizedLine (homeomorph)
open PurePunctured (Compactification)
open DeligneMarked (Mark)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Curves Small)
open DeligneDimensionOne (Curve)
open DeligneGeometry (Mixed)
open BoundaryCanonical (Probe)
open DeligneLineHodge (W₀ F₁)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryDeligne (Functorial Structure)
open BoundaryRelative (Ready Closed)
open DeligneCurves (mixed)
open BoundaryCanonical (forget)
variable {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]
  {V D:Mark (affine R)} (c:Curves (affine R)) (t:Algebraic V)

open BoundaryPointBranches (Good Ordinary)
open BoundaryPoints (Line)

theorem rational_dim (e:Line ℂ R):Ring.KrullDimLE 1 R:=by
  obtain ⟨_,⟨a⟩⟩:=e
  obtain ⟨T⟩:=DeligneRationalExistence.rational a
  have h:ringKrullDim T.P.Ring≤1:=by
    rw [←PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact small T.P
  let _:=T.f.toRingHom.toAlgebra
  have : Module.Finite R T.P.Ring:=T.birational.finite
  apply Ring.krullDimLE_iff.mpr
  apply iSup_le
  intro p
  exact (SpecializationDimension.dim_ascend R T.P.Ring T.birational.inj
    (Order.le_krullDim_iff.mpr ⟨p,rfl⟩)).trans h

theorem dimension (s:Ordinary (⊤:Ideal R)):Small (affine R):=by
  change topologicalKrullDim (PrimeSpectrum R) ≤ 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  apply (Ring.krullDimLE_iff (n:=1)).mp
  apply Ring.krullDimLE_one_iff.mpr
  intro p hp
  have:=hp
  obtain ⟨r,hr,e⟩:=Ideal.exists_minimalPrimes_le (bot_le:⊥≤p)
  by_cases t:r=p
  · exact .inl (t ▸ hr)
  rcases s r hr (fun a=>hr.isPrime.ne_top (top_unique a)) with q|q
  · exact (t (q.eq_of_le hp.ne_top e)).elim
  have:=hr.isPrime
  have:=rational_dim q
  let f:=Ideal.Quotient.mk r
  have b:RingHom.ker f≤p:=by rwa [Ideal.mk_ker]
  have u:(p.map f).comap f=p:=by
    rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,sup_eq_left]
    exact b
  have n:p.map f≠⊥:=by
    intro h
    rw [h] at u
    change RingHom.ker f=p at u
    rw [Ideal.mk_ker] at u
    exact t u
  have z:=(Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective b).isMaximal_of_ne_bot n
  exact .inr (u ▸ Ideal.comap_isMaximal_of_surjective f Ideal.Quotient.mk_surjective (K:=p.map f))

end d77dim

/-!
## Exact equality with Deligne's compactification and modification filtrations
-/

section d77cert

open scoped Classical Schemes AffineRings AlgebraicGeometry
open Schemes (affine specMap Point along)
open DeligneKummer (Poles Marks)
open DeligneLineBetti (distinct)
open DeligneNormalizedLine (homeomorph)
open PurePunctured (Compactification)
open DeligneMarked (Mark)
open DeligneClosedSupports (Algebraic)
open DeligneCurveDimension (Curves Small)
open DeligneDimensionOne (Curve)
open DeligneGeometry (Mixed)
open BoundaryCanonical (Probe)
open DeligneLineHodge (W₀ F₁)
open Cycles.Transport (pair)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryDeligne (Functorial Structure)
open BoundaryRelative (Ready Closed)
open DeligneCurves (mixed)
open BoundaryCanonical (forget)
variable {R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]
  {V D:Mark (affine R)} (c:Curves (affine R)) (t:Algebraic V)

open BoundaryPointBranches (Good Ordinary ordinary)
open DeligneRationalCurves (locus) in
theorem relative (I:Ideal R)(a:Good ℂ I):mixed c (DeligneClosedSupports.immersion (Schemes.cut I)) 1
    =(BoundaryPointLocus.single I a).1.mixed:=
  identifies c _ ⟨I,rfl⟩ (BoundaryPointLocus.single I a).1

structure Claims:Prop where
  compact:∀{n m:ℕ}{P:Poles ℂ n}(M:Marks P m),Nonempty (Compactification (affine P.Ring)) ∧
    ∀T:Compactification (affine P.Ring),actual M=T.degreeOne (finite M) ∧
    (DeligneLineHodge.mixed (distinct M)).Maps (actual M) (pull 1 (iso M).inv) ∧
    (actual M).Maps (DeligneLineHodge.mixed (distinct M)) (pull 1 (iso M).hom)
  curves:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]
    {V:Mark (affine R)}(c:Curves (affine R))(m:Algebraic V),Functorial (mixed c m 1)
    ∧ (Closed V→∀s:Ready V,mixed c m 1=s.mixed)
  rational:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R]
    (t:Curves (affine R))(I:Ideal R)(a:Good ℂ I),
    mixed t (DeligneClosedSupports.immersion (Schemes.cut I)) 1=(BoundaryPointLocus.single I a).1.mixed
  dimension:∀{R:Type}[CommRing R][Algebra ℂ R][Algebra.FiniteType ℂ R],Ordinary (⊤:Ideal R)→Small (affine R)

theorem verified:Claims:=⟨fun M=>⟨completed _,fun T=>⟨agrees M T,by rw [agrees M T];exact into M T,line M⟩⟩,
  fun c m=>⟨functorial c m,identifies c m⟩,@relative,@dimension⟩

end d77cert

end
end SharpPeriods.BoundaryCurveHodge
