module

public import PeriodDeligneOpenPolarizations

@[expose] public section

/-! # Griffiths transversality and the joint filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedOpenVariation
open Filter CategoryTheory AlgebraicGeometry PureCup
open GeometricPeriods (Pair)
open Schemes (Space Point along)
open DeligneCech (points)
open scoped Schemes Topology
open DeligneStrata (Structure)
open DeligneOpenPeriodRows (take motion)
open DeligneTracedMotion (Clean)
variable {S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
open CompactRows (first)
open PurePunctured (Compactification)
variable {U:Space} (E:Compactification U) [T2Space (Point U)]
    (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (q:∀j x,L.mark j x=along (b j) x)

open CompactHodge (Isomorphism fiber exactL)
open DeligneRelativeCup (strip)
variable (h:Isomorphism L) (x:Point S)

open DeligneOpenMarking (absolute family projection kernel weight maps onto intrinsic)
open PureLogarithm (Log)
open DeligneOpenPeriodRows (period Extends)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open DeligneOpenGenerators (col free span high_span extends')
open DeligneOpenMarking (top bottom limit effective graded travels)
open DeligneStrata (F W)
open CompactLimits (Parallel)
open DeligneSystems (travel Realized)
local notation "M" => family E L h
omit [T2Space (Point U)] in
theorem down {p:ℤ} (g:p≤0) : F M p=⊤ :=
  funext fun x => (effective E L h x).flag _ false g
omit [T2Space (Point U)] in
theorem up {p:ℤ} (g:1<p) : F M p=⊥ :=
  funext fun x => bot_unique (((M x).down (by omega : 2≤p)).trans_eq (limit E L h x))
omit [T2Space (Point U)] in
theorem low {j:ℤ} (g:j<0) : W M j=⊥ :=
  funext fun x => (effective E L h x).low _ g
omit [T2Space (Point U)] in
theorem high {j:ℤ} (g:2≤j) : W M j=⊤ :=
  funext fun x => top_unique ((top E L h x).ge.trans ((M x).up g))
theorem parallel (j:ℤ) : Parallel (W M j) := by
  by_cases p:0≤j
  · apply BettiModel.parallel _ 1 P.stable (RelativeBetti.contracts_scheme S).joins
    intro x y γ v
    change travel (P:=first P) γ v∈(M y).W j ↔ v∈(M x).W j
    rw [weight E L h y j p,weight E L h x j p]
    change projection L h y (CompactRows.Move (first P) γ v)∈(absolute E).W j ↔ _
    rw [travels E];rfl
  exact CompactLimits.extreme (.inl (low E L h (not_le.mp p)))

variable {d:ℤ} (D:PerversePeriods.Realization (first P) d)
theorem flat_part (j:ℤ) : HodgeFlags.Step D.image (W M j) := by
  have t:HodgeWeights.Rational (W M j):=fun x=>(RationalHodge.rational_iff _ _).mp ((M x).rational j)
  obtain ⟨Y,r,_⟩:=(HodgeWeights.correspondence D _ t).mp (parallel E L h j)
  exact (HodgeFlags.criterion _ _).mpr ⟨Y,r⟩
include q h
theorem steps (j:ℤ) : HodgeFlags.Step D.image (RegularSections.span (col E L j)) :=
  RegularSections.subbundle D.image (col E L j) (fun i => (extends' E L b q j i d D).1)
    (fun x=>free E L h x j)
theorem filtered : HodgeFlags.Variation D (F M) where
  decreasing _ x := (M x).down (by omega)
  step p := by
    rcases lt_trichotomy p 1 with a|rfl|a
    · rw [down E L h (by omega),←high E L h (j:=2) le_rfl];exact flat_part E L h D 2
    · rw [high_span];exact steps E L b q h D 2
    rw [up E L h a,←low E L h (j:= -1) (by decide)];exact flat_part E L h D (-1)
  transverse := LogarithmicFlags.transverse _ _ (fun p => by
    by_cases a:p≤0
    · exact Or.inl (congrFun (down E L h a))
    exact Or.inr (congrFun (up E L h (show 1<p+1 by omega))))
theorem joint (j p:ℤ) : HodgeFlags.Step D.image (W M j⊓F M p) := by
  rcases lt_trichotomy p 1 with a|rfl|a
  · rw [down E L h (by omega),inf_top_eq];exact flat_part E L h D j
  · by_cases s:0≤j
    · rw [inf_comm,span E L h j s];exact steps E L b q h D j
    rw [low E L h (not_le.mp s),bot_inf_eq,←low E L h (not_le.mp s)]
    exact flat_part E L h D j
  rw [up E L h a,inf_bot_eq,←up E L h a];exact (filtered E L b q h D).step p
theorem ordinary : SaitoPolarizations.Ordinary M :=
  ⟨effective E L h,parallel E L h,fun _ D=>filtered E L b q h D,fun _ D=>joint E L b q h D⟩

end SharpPeriods.DeligneMarkedOpenVariation


end

/-! ## Monodromy fixes each graded piece -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedOpenVariation
open Filter CategoryTheory AlgebraicGeometry PureCup
open GeometricPeriods (Pair)
open Schemes (Space Point along)
open DeligneCech (points)
open scoped Schemes Topology
open DeligneStrata (Structure)
open DeligneOpenPeriodRows (take motion)
open DeligneTracedMotion (Clean)
variable {S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
open CompactRows (first)
open PurePunctured (Compactification)
variable {U:Space} (E:Compactification U) [T2Space (Point U)]
    (L:CompactMotion.Marking P.space (points U) n)
    (b:Fin n→(S⟶U)) (q:∀j x,L.mark j x=along (b j) x)

open CompactHodge (Isomorphism fiber exactL)
open DeligneRelativeCup (strip)
variable (h:Isomorphism L) (x:Point S)

open DeligneOpenMarking (absolute family projection kernel weight maps onto intrinsic)
open PureLogarithm (Log)
open DeligneOpenPeriodRows (period Extends)
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve PureOpen.finite_ambient

open DeligneOpenGenerators (col free span high_span extends')
open DeligneOpenMarking (top bottom limit effective graded travels)
open DeligneStrata (F W)
open CompactLimits (Parallel)
open DeligneSystems (travel Realized)
local notation "M" => family E L h
theorem zero_path {x y : Point S} (γ : Path x y) {a : MixedComparison.V (first P) x}
    (t : a∈(M x).W 0) : travel γ a∈(M y).W 0 := by
  rw [kernel] at t ⊢
  exact (travels E L h γ a).trans t

theorem zero_loop {x : Point S} (γ : Path x x) {a : MixedComparison.V (first P) x}
    (t : a∈(M x).W 0) : travel γ a=a := by
  obtain ⟨p,rfl⟩ := (bottom E L h x).le t
  exact L.flat γ P.stable p

theorem one_path {x y : Point S} (γ : Path x y) (p : ℤ) {a : MixedComparison.V (first P) x}
    (t : a∈(M x).F p) : travel γ a∈(M y).F p⊔(M y).W 0 := by
  have s := ((maps E L h y).identifies (onto L h y) p).1
  obtain ⟨b,u,g⟩ := s.ge ((maps E L h x).hodge p t)
  have k : travel γ a-b∈(M y).W 0 := by
    rw [kernel]
    change projection L h y (CompactRows.Move (first P) γ a-b)=0
    rw [map_sub,travels E,g,sub_self]
  exact Submodule.mem_sup.mpr ⟨b,u,_,k,by abel⟩


theorem difference {x:Point S} (γ:Path x x) (a:MixedComparison.V (first P) x) :
    travel γ a-a∈(M x).W 0 := by
  rw [kernel]
  change projection L h x (CompactRows.Move (first P) γ a-a)=0
  rw [map_sub,travels E,sub_self]
theorem loops (j:Fin 3) : ConstantGrades.Loops M 0 j := by
  intro x γ a k
  fin_cases j
  · rw [zero_loop E L h γ k,sub_self];exact Submodule.zero_mem _
  · exact difference E L h γ a
  exact (M x).up (show (0:ℤ)≤1 by decide) (difference E L h γ a)

theorem positive {x y:Point S} (γ:Path x y) (p j:ℤ) (t:1≤j)
    (a:MixedComparison.V (first P) x) (u:a∈(M x).F p) (k:a∈(M x).W j):
    travel γ a∈(M y).F p⊓(M y).W j⊔(M y).W (j-1) := by
  obtain ⟨m,hm,w,hw,e⟩:=Submodule.mem_sup.mp (one_path E L h γ p u)
  have r:travel γ a∈(M y).W j:=by
    rw [weight E L h _ _ (by omega : 0≤j)] at k ⊢
    change projection L h y (CompactRows.Move (first P) γ a)∈(absolute E).W j
    rw [travels E];exact k
  have v:m∈(M y).W j:=by
    rw [←e] at r
    exact (add_sub_cancel_right m w) ▸ ((M y).W j).sub_mem r ((M y).up (by omega) hw)
  exact Submodule.mem_sup.mpr ⟨m,⟨hm,v⟩,w,(M y).up (by omega) hw,e⟩
theorem paths (j:Fin 3) : ConstantGrades.Paths M 0 j := by
  intro x y γ p a u k
  fin_cases j
  · change travel γ a∈(M y).F p⊓(M y).W 0⊔(M y).W (-1)
    by_cases r:p≤0
    · rw [show (M y).F p=⊤ from (effective E L h y).flag _ false r,top_inf_eq]
      exact Submodule.mem_sup_left (zero_path E L h γ k)
    have e:a=0:=((effective E L h x).neutral _ false (lt_of_not_ge r)).le ⟨u,k⟩
    rw [e,map_zero];exact Submodule.zero_mem _
  · exact positive E L h γ p 1 le_rfl a u k
  exact positive E L h γ p 2 (by decide) a u k

include q in
theorem realized : Realized M 0 3 := by
  have c (x) (j : Fin 3) : Nonempty (DeligneSystems.At M 0 3 x j) := by
    unfold DeligneSystems.At
    rw [DeligneSystems.lower,DeligneSystems.upper]
    apply DeligneLayers.construct (M x) (effective E L h x)
    exact graded E L h x _
  exact DeligneOpenPolarizations.verified (ordinary E L b q h)
    ⟨fun x=>(effective E L h x).negative,top E L h⟩ ⟨fun x j=>(c x j).some⟩
    (fun j => ⟨loops E L h j,paths E L h j⟩)

def Claims:=∀{S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
  {U:Space} (E:Compactification U) [T2Space (Point U)] (L:CompactMotion.Marking P.space (points U) n)
  (b:Fin n→(S⟶U)) (_:∀j x,L.mark j x=along (b j) x) (h:Isomorphism L),
    Realized (family E L h) 0 3
theorem verified:Claims:=@realized

end SharpPeriods.DeligneMarkedOpenVariation
