module

public import PeriodDeligneLayers
public import PeriodDeligneStrata
public import PeriodBoundaryMixed

@[expose] public section

/-! # Uniformly indexed graded polarizations of a geometric variation -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSystems
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open scoped Schemes Topology
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  (M:Structure P) (d l:ℕ)

abbrev index (j:ℕ) : ℤ := d+j
abbrev slot (j:Fin (l+1)) : ℤ := index d j.val-1
abbrev depth (j:Fin l) := d+j.val
theorem monotone : Monotone (slot d l) := by
  intro i j a
  change i.val≤j.val at a
  unfold slot index
  omega
abbrev weights : Fin (l+1)→Flag P := W M ∘ slot d l
abbrev flags := MixedFlags.betti (weights M d l) (F M) (fun _ => 0)
abbrev lo (x:Schemes.Point S) (j:Fin l) := weights M d l j.castSucc x
abbrev hi (x:Schemes.Point S) (j:Fin l) := weights M d l j.succ x
abbrev At (x:Schemes.Point S) (j:Fin l) := Layer (P.lattice.carrier x) (lo M d l x j) (hi M d l x j) (M x).F (depth d l j)
abbrev Layers := ∀x j,At M d l x j
abbrev Span := (∀x,(M x).W (index d 0-1)=⊥) ∧ (∀x,(M x).W (index d l-1)=⊤)
theorem upper (x) (j:Fin l) : hi M d l x j=(M x).W (depth d l j) := by
  change (M x).W (index d (j.val+1)-1)=_
  congr 1
  unfold index depth;omega
theorem lower (x) (j:Fin l) : lo M d l x j=(M x).prev (depth d l j) := by
  change (M x).W (index d j.val-1)=(M x).W (↑(depth d l j)-1)
  unfold index depth
  rw [Nat.cast_add]

theorem all (h:Variation M) : Span M 0 (P.degree+1) := by
  constructor
  · exact fun x => (h.effective x).negative
  intro x
  rw [show index 0 (P.degree+1)-1=P.degree by unfold index;omega]
  exact h.top x

theorem pointwise (h:Variation M) (p:∀x,DeligneGradedPolarization.All (M x)) :
    Nonempty (Layers M d l) := by
  have a (x) (j:Fin l) : Nonempty (At M d l x j) := by
    unfold At
    rw [upper,lower]
    exact DeligneLayers.construct (M x) (h.effective x) _ (p x _)
  exact ⟨fun x j => (a x j).some⟩

variable {M d l} (B:Layers M d l)
abbrev value (x:Schemes.Point S) (i:Fin l) (a b:V P x) :=
  (B x i).H.B ((B x i).H.conjugate ((flags M d l).cls x i a)) ((flags M d l).cls x i b)
def Flat := ∀i x a,a∈P.germs x → ∀b,b∈P.germs x → a x∈hi M d l x i → b x∈hi M d l x i →
  ∀ᶠ y in 𝓝 x,value B y i (a y) (b y)=value B x i (a x) (b x)

def polarization (s:Span M d l) (f:Flat B) : (flags M d l).Polarization (depth d l) where
  first := s.1
  last := s.2
  H x i := (B x i).H
  induced x i := (B x i).membership
  flat := f

def system (s:Span M d l) (f:Flat B) : MixedFlags.System P l (index d) where
  W := weights M d l
  G := F M
  n := depth d l
  a _ := 0
  graded := polarization B s f
  rational := ⟨fun x i => (RationalHodge.rational_iff _ _).mp ((M x).rational (slot d l i)),
    fun x i => (B x i).conjugation,fun x i => (B x i).rational⟩
  increasing j _ := by unfold index;omega
  index i := by unfold index depth;omega

end SharpPeriods.DeligneSystems


end

/-! ## Admitting any regular shifted left-module realization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSystems
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open scoped Schemes Topology
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  (M:Structure P) (d l:ℕ)

def Identifies (T:MixedFlags.System P l (index d)) :=
  T.W=weights M d l ∧ T.G=F M ∧ T.n=depth d l ∧ T.a=fun _ => 0
def Realized := ∃T:MixedFlags.System P l (index d),Identifies M d l T ∧
  ∀s (D:PerversePeriods.Realization P s),MixedFlags.Accepted T D
def Admissible := ∃T:MixedFlags.System P l (index d),Identifies M d l T ∧
  ∀s (D:PerversePeriods.Realization P s),MixedFlags.Accepted T D ∧ BoundaryMixed.Both T D

variable {M d l} (v:Variation M) (B:Layers M d l) (s:Span M d l) (f:Flat B)
include v in
theorem accepted {z:ℤ} (D:PerversePeriods.Realization P z) : MixedFlags.Accepted (system B s f) D :=
  v.accepted z D l _ (monotone d l)
include v B s f in
theorem realizes : Realized M d l :=
  ⟨system B s f,⟨rfl,rfl,rfl,rfl⟩,fun _ => accepted v B s f⟩
theorem single (h:Realized M d l) (r:∀x j,weights M d l j x=⊥ ∨ weights M d l j x=⊤) : Admissible M d l := by
  obtain ⟨T,e,t⟩ := h
  have w : AdmissibleBetti.Single (BoundaryMixed.weights T) := by
    change ∀x j,T.W j x=⊥ ∨ T.W j x=⊤
    rwa [e.1]
  exact ⟨T,e,fun s D => ⟨t s D,BoundaryMixed.single T D (t s D) w⟩⟩
theorem one (h:Realized M d 1) : Admissible M d 1 := by
  obtain ⟨T,e,t⟩ := h
  exact ⟨T,e,fun s D => ⟨t s D,BoundaryMixed.one_weight D T (t s D)⟩⟩

end SharpPeriods.DeligneSystems


end

/-! ## Transport on the graded integral Betti lattices -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSystems
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open scoped Schemes Topology
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  (M:Structure P) (d l:ℕ)

variable {M d l} (v:Variation M)
  {x y:Schemes.Point S} (γ:Path x y) (j:Fin l)
include v in
theorem parallel (i:Fin (l+1)) : Hodge.Parallel P.germs (fun x a => a∈weights M d l i x) :=
  (v.accepted 0 (PerversePeriods.canonical P 0) l _ (monotone d l)).parallel i

abbrev travel := RationalHodge.fiber P γ 1 γ.target
include v in
theorem moves (i:Fin (l+1)) : Agrees (travel (P:=P) γ) (weights M d l i x) (weights M d l i y) :=
  RationalHodge.transport P.space P.degree P.stable γ 1 γ.target (RelativeBetti.contracts_scheme S).joins
    (fun z => weights M d l i z) (parallel v i)
abbrev space (M:Structure P) (d:ℕ) (x:Schemes.Point S) (j:Fin l) :=
  RationalHodge.grade (lo M d l x j) (hi M d l x j)
abbrev lattice (M:Structure P) (d:ℕ) (x:Schemes.Point S) (j:Fin l) :=
  RationalHodge.graded (lo M d l x j) (hi M d l x j) (P.lattice.carrier x)
def act : space M d x j≃ₗ[ℂ]space M d y j :=
  RationalHodge.map (travel (P:=P) γ) (moves v γ j.castSucc) (moves v γ j.succ)

theorem integral : Agrees (act (d:=d) v γ j) (lattice M d x j) (lattice M d y j) :=
  RationalHodge.maps _ _ _ (RationalHodge.lattice P γ 1 γ.target)
theorem cls (a:hi M d l x j) :
    (flags M d l).cls y j (travel (P:=P) γ a.val) = act v γ j ((flags M d l).cls x j a.val) := by
  have e : (travel (P:=P) γ) a.val∈(flags M d l).high y j := (moves (d:=d) v γ j.succ a.val).mpr a.prop
  have f : a.val∈(flags M d l).high x j := a.prop
  unfold MixedComparison.Flags.cls
  rw [dite_eq_left e,dite_eq_left f]
  rfl

theorem constant {U:Set (Schemes.Point S)} {a:∀x,V P x} (ha:P.space.Flat P.degree U a) (hg:∀t,γ t∈U) :
    a y=travel (P:=P) γ (a x) := by
  apply LinearMap.ext
  intro b
  obtain ⟨z,rfl⟩ := (RationalHodge.chain P.space P.degree P.stable γ 1 γ.target).surjective b
  exact (ha γ hg z _ (RationalHodge.enters P.space P.degree P.stable γ 1 γ.target z).symm).symm.trans
    (RationalHodge.evaluate P.space P.degree P.stable γ 1 γ.target z (a x)).symm

variable (B:Layers M d l)
theorem real (a:space M d x j) :
    (B y j).H.conjugate (act v γ j a)=act v γ j ((B x j).H.conjugate a) :=
  (B x j).real_eq _ _ _ (RationalHodge.lattice P γ 1 γ.target) (B y j) a
def Preserves := ∀a b:space M d x j,(B y j).H.B (act v γ j a) (act v γ j b)=(B x j).H.B a b
def Invariant := ∀j (x y:Schemes.Point S) (γ:Path x y),Preserves v γ j B

theorem preserves (h:Preserves v γ j B) (a b:hi M d l x j) :
    value B y j (travel (P:=P) γ a.val) (travel (P:=P) γ b.val)=value B x j a.val b.val := by
  unfold value
  erw [cls v γ j a,cls v γ j b,real v γ j B]
  exact h _ _

theorem flat (h:Invariant v B) : Flat B := by
  rintro i s a ⟨U,hU,ha⟩ b ⟨T,hT,hb⟩ va vb
  filter_upwards [(RelativeBetti.contracts_scheme S).joins s (U∩T) (inter_mem hU hT)] with t ht
  obtain ⟨δ,hδ⟩ := ht
  rw [constant δ ha (fun t => (hδ t).1),constant δ hb (fun t => (hδ t).2)]
  exact preserves v δ i B (h i s t δ) ⟨a s,va⟩ ⟨b s,vb⟩

end SharpPeriods.DeligneSystems


end

/-! ## Equivalent criteria and the single-weight boundary theorem -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneSystems
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open scoped Schemes Topology
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  (M:Structure P) (d l:ℕ)

variable {M d l} (v:Variation M) (B:Layers M d l) (s:Span M d l)
include s in
theorem invariant (f:Flat B) : Invariant v B := by
  let T := system B s f
  let z : MixedComparison.Data P (depth d l) := ⟨flags M d l,polarization B s f⟩
  have c := v.accepted 0 (PerversePeriods.canonical P 0) l _ (monotone d l)
  have w : RationalHodge.Weights z := ⟨fun x i => c.rising i x,c.parallel⟩
  exact fun i _ _ γ a b => RationalHodge.pairing γ 1 γ.target w i T.rational a b

structure Claims : Prop where
  constructs : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} (M:Structure P) (h:Variation M)
    (d l:ℕ),Span M d l → ∀B:Layers M d l, (Invariant h B ↔ Flat B) ∧ (Flat B → Realized M d l)
  single : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} (M:Structure P) (d l:ℕ),Realized M d l →
    (∀x j,weights M d l j x=⊥ ∨ weights M d l j x=⊤) → Admissible M d l
theorem verified : Claims := ⟨fun _ h _ _ s B => ⟨⟨flat h B,invariant h B s⟩,realizes h B s⟩,@single⟩

end SharpPeriods.DeligneSystems
