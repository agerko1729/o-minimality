module

public import PeriodDeligneGradedImage

@[expose] public section

/-! # Integral representatives of a rational graded polarization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralSystem
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry
open RationalHodge (Agrees)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems
open DeligneGradedImage (Lines)
open scoped Schemes
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
   {M:Structure P} {d l:ℕ} (h:Variation M)

variable (T:(flags M d l).Polarization (depth d l))
abbrev data : MixedComparison.Data P (depth d l) := ⟨flags M d l,T⟩
variable (r:RationalHodge.RationalData (data T)) (x:Schemes.Point S) (i:Fin l)

theorem step (p:ℤ) : DeligneLayers.filtration (lo M d l x i) (hi M d l x i) (M x).F p =
    (T.H x i).pure.tail (MixedStrictness.level (depth d l i) 0 p) := by
  ext v
  obtain ⟨y,rfl⟩ := (RationalHodge.low (lo M d l x i) (hi M d l x i)).mkQ_surjective v
  exact (DeligneLayers.induces _ _ _ y p).symm.trans (MixedFlags.quotient_step T
    (fun _ _ u x => (M x).down u) x i p y)

theorem full : Hodge.Full (lattice M d x i) := by
  unfold lattice
  rw [lower,upper]
  exact (M x).gr_full _
include r in
theorem integral : ∃(D:At M d l x i) (t:ℂ),t≠0 ∧ D.H.B=t • (T.H x i).B := by
  have g := full (M:=M) (d:=d) x i
  have v : lattice M d x i⊆RationalHodge.Q (data T) x i := by
    rintro y ⟨a,ha,rfl⟩
    exact ⟨a,RationalHodge.integral _ ha,rfl⟩
  have c : (T.H x i).conjugate=RationalHodge.conjugate g :=
    (RationalHodge.real_structure g).choose_spec.2 _ (fun a ha => r.conjugation _ _ a (v ha))
  obtain ⟨a,ha,he⟩ := RationalHodge.denominator g (T.H x i).B (fun b hb c hc => r.values _ _ b (v hb) c (v hc))
  let E := DeligneMinimal.scale (T.H x i) (a:ℝ) (by exact_mod_cast ha)
  have e : ∀y∈lattice M d x i,∀z∈lattice M d x i,E.B y z∈RationalHodge.ZC := by
    intro y hy z hz
    change (a:ℂ)*(T.H x i).B y z∈_
    rw [←nsmul_eq_mul]
    exact he y hy z hz
  exact ⟨⟨g,E,c,e,step T x i⟩,a,Nat.cast_ne_zero.mpr ha.ne',rfl⟩
end SharpPeriods.DeligneIntegralSystem


end

/-! ## Recovering integral polarizations and their parallel lines -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneIntegralSystem
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry
open RationalHodge (Agrees)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems
open DeligneGradedImage (Lines)
open scoped Schemes
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
   {M:Structure P} {d l:ℕ} (h:Variation M)

theorem fromData (T:(flags M d l).Polarization (depth d l)) (r:RationalHodge.RationalData (data T)) :
    Span M d l ∧ Lines h d l := by
  have q := h.accepted 0 (PerversePeriods.canonical P 0) l _ (monotone d l)
  have w : RationalHodge.Weights (data T) := ⟨fun x i => q.rising i x,q.parallel⟩
  choose C a ha ea using integral T r
  refine ⟨⟨T.first,T.last⟩,C,fun i x y γ => ?_⟩
  rw [ea,ea]
  apply DeligneProportional.change _ _ _ _ (ha x i) (ha y i)
  refine ⟨1,one_ne_zero,fun b c => ?_⟩
  rw [one_mul]
  exact RationalHodge.pairing γ 1 γ.target w i r b c

theorem recover (s:Realized M d l) : Span M d l ∧ Lines h d l := by
  obtain ⟨⟨w,g,n,a,T,r,k,b⟩,⟨e,u,p,t⟩,_⟩ := s
  change w=weights M d l at e
  change g=F M at u
  change n=depth d l at p
  change a=(fun _ => 0) at t
  subst w;subst g;subst n;subst a
  exact fromData h T r

theorem criterion : Realized M d l ↔ Span M d l ∧ Lines h d l :=
  ⟨recover h,fun q => DeligneGradedImage.realizes h q.1 q.2⟩
theorem primitive (s:Realized M d l) :
    ∃B:Layers M d l,DeligneProportional.Primitive B ∧ Invariant h B := by
  obtain ⟨t,C,z⟩ := recover h s
  obtain ⟨A,_,b⟩ := DeligneProportional.parallel h C t z
  exact ⟨A,b⟩

structure Claims : Prop where
  integral : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} {M:Structure P} {d l:ℕ} (h:Variation M),
    (Realized M d l ↔ Span M d l ∧ Lines h d l) ∧
    (Realized M d l → ∃B:Layers M d l,DeligneProportional.Primitive B ∧ Invariant h B)
theorem verified : Claims := ⟨fun h => ⟨criterion h,primitive h⟩⟩
end SharpPeriods.DeligneIntegralSystem
