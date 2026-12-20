module

public import PeriodDeligneMarkedOpenVariation

@[expose] public section

/-! # The Hodge and weight spaces retain their intersection ranks in every canonical extension -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedOpenLimits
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

open DeligneMarkedOpenVariation (low down up parallel flat_part zero_loop difference realized)
open CompactRows (High value Move)
open Matrix
open Hodge (Vec)
open DeligneSystems (Identifies index Admissible)
variable {d : ℤ} {D : PerversePeriods.Realization (first P) d} {c : ℝ}
    (u : BoundaryInvariance.Frame D c) {e : ℕ} {he : 0<e} (Q : u.Chart he {0})
include q in
theorem intersection {i p : ℤ} (w : HodgeFlags.Step D.image (W M i))
    (f : HodgeFlags.Step D.image (F M p)) :
    CompactLimits.Stable u Q (F M p) (W M i) := by
  have r := parallel E L h i
  by_cases k : i<0
  · exact CompactLimits.zero u Q w r (low E L h k)
  apply CompactLimits.stable u Q f w r
  by_cases j : p=1
  · subst p
    apply DeligneLogLimits.images u (motion E L b) Q f (col E L 2) _ (high_span E L h) w
    · intro x
      change (L.shift x).range ≤ (M x).W i
      rw [← bottom E L h x]
      exact (M x).up (by omega)
    intro i
    obtain ⟨a,v,t,_⟩ := (extends' E L b q 2 i d D).2 c u
    exact ⟨a,v,t⟩
  have a : Parallel (F M p) := CompactLimits.extreme (by
    rcases lt_or_gt_of_ne j with m|m
    · exact Or.inr (down E L h (by omega))
    exact Or.inl (up E L h m))
  exact (CompactLimits.fixed u Q f a).mono fun _ g => g.le.trans le_sup_left

include q in
theorem compatible {l m : ℕ} {T : MixedFlags.System (first P) l (index m)}
    (k : Identifies M m l T) (t : MixedFlags.Accepted T D) : u.Free T Q := by
  apply (BoundaryMixed.rank_iff T D _ _ Q t).mpr
  intro i p
  have a := BoundaryMixed.weight T t i
  have f := t.filtered.step p
  rw [k.1] at a
  rw [k.2.1] at f
  rw [k.1,k.2.1]
  exact intersection E L b q h u Q a f

end SharpPeriods.DeligneMarkedOpenLimits


end

/-! ## Integral conjugation detects pointwise fixation on the first two weights -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedOpenLimits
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

open DeligneMarkedOpenVariation (low down up parallel flat_part zero_loop difference realized)
open CompactRows (High value Move)
open Matrix
open Hodge (Vec)
open DeligneSystems (Identifies index Admissible)
variable {d : ℤ} {D : PerversePeriods.Realization (first P) d} {c : ℝ}
    (u : BoundaryInvariance.Frame D c) {e : ℕ} {he : 0<e} (Q : u.Chart he {0})
theorem opposed {V : Type} [AddCommGroup V] [Module ℂ V] {L : Set V} (Z : DeligneGeometry.Mixed L)
    (f : Module.End ℂ V) (r : MapsTo f L (RationalHodge.fractions L))
    (h : ∀ x∈Z.F 1⊓Z.W 1,f x=x) (w : ∀ x∈Z.W 0,f x=x) {y:V} (v:y∈Z.W 1) : f y=y := by
  let J := Deligne.Conjugation.lattice Z.full
  obtain ⟨p,hp,b,hb,rfl⟩ := Submodule.mem_sup.mp ((Z.opposed 1).spans false 1 v)
  obtain ⟨z,hz,k,hk,rfl⟩ := Submodule.mem_sup.mp hp
  have t : RationalHodge.conjugate Z.full k∈Z.W 1 := by
    exact (RationalHodge.restricts Z.full (Z.W 1) (Z.rational 1) ⟨k,hk.2⟩).symm ▸ Subtype.property _
  have g : f k=k := J.invol.injective
    ((RationalHodge.natural Z.full Z.full f r k).trans (h _ ⟨hk.1,t⟩))
  rw [map_add,map_add,h _ hz,g,w _ hb]

theorem fixes {x : Point S} (γ : Path x x)
    (k : ∀ i,Move (first P) γ (col E L 1 i x)=col E L 1 i x)
    {v : MixedComparison.V (first P) x} (s:v∈(M x).W 1) : Move (first P) γ v=v := by
  let f := (Move (first P) γ).toLinearMap
  have t : MapsTo f ((first P).lattice.carrier x) (RationalHodge.fractions ((first P).lattice.carrier x)) :=
    fun _ d => RationalHodge.integral _ ((RationalHodge.lattice (first P) γ 1 γ.target _).mpr d)
  refine opposed (M x) f t ?_ (fun _ t=>zero_loop E L h γ t) s
  have a : (M x).F 1⊓(M x).W 1≤(f-LinearMap.id).ker := by
    change (F M 1⊓W M 1) x≤_
    rw [span E L h 1 (by decide),Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    exact sub_eq_zero.mpr (k i)
  exact fun _ g => sub_eq_zero.mp (a g)

end SharpPeriods.DeligneMarkedOpenLimits


end

/-! ## The logarithmic residue crosses two weight steps on every ramified trait -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedOpenLimits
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

open DeligneMarkedOpenVariation (low down up parallel flat_part zero_loop difference realized)
open CompactRows (High value Move)
open Matrix
open Hodge (Vec)
open DeligneSystems (Identifies index Admissible)
variable {d : ℤ} {D : PerversePeriods.Realization (first P) d} {c : ℝ}
    (u : BoundaryInvariance.Frame D c) {e : ℕ} {he : 0<e} (Q : u.Chart he {0})
theorem identify {z:ℂ} (r:0<z.im) (j:ℤ) :
    u.Limit Q (W M j)=((M (u.cover.p z)).W j).comap (u.cover.b z).toLinearMap :=
  (BoundaryTransport.limit D u.C u.A u.Y Q (parallel E L h j) BoundaryLattice.zero_separate
    (flat_part E L h D j)).trans (BoundaryTransport.constant _ _ (parallel E L h j) Hodge.i_upper r)

include q in
theorem deck :
    (∀v∈u.Limit Q (W M 1),v ᵥ* u.Y.M=v) ∧
    (∀v,v ᵥ* u.Y.M-v∈u.Limit Q (W M 0)) := by
  have t (i : Fin (DeligneOpenGenerators.size E 1)) :
      ∃s,0≤s ∧ ∀z,High z s → value u (col E L 1 i) z ᵥ* u.Y.M=value u (col E L 1 i) z := by
    obtain ⟨a,v,t,k⟩ := (extends' E L b q 1 i d D).2 c u
    obtain ⟨s,j,l⟩:=DeligneLogLimits.shift u t
    exact ⟨s,j,fun z r=>by rw [(l z r).1,k le_rfl,smul_zero,add_zero]⟩
  obtain ⟨s,p,t⟩ := CompactLimits.simultaneous t
  obtain ⟨z,r⟩ := CompactRows.mark s
  let m : Path z (z+1) :=
    { toFun := fun t => z+(t.val:ℂ)
      continuous_toFun := continuous_const.add (Complex.continuous_ofReal.comp continuous_subtype_val)
      source' := by simp
      target' := by simp }
  have k : RelativeBetti.Monodromy.upper m := by
    intro j
    change 0<(z+(j.val:ℂ)).im
    simpa using p.trans_lt r
  let γ := BoundaryTransport.loop D u.C u.A u.Y m k
  let f := u.cover.b z
  have j (v : Vec u.C.r) : Move (first P) γ (f (v ᵥ* u.Y.M))=f v :=
    BoundaryTransport.cohomology _ _ m k v
  have g (i : Fin (DeligneOpenGenerators.size E 1)) : Move (first P) γ (col E L 1 i _)=col E L 1 i _ := by
    have l := j (value u (col E L 1 i) z)
    have w : f (value u (col E L 1 i) z)=col E L 1 i _ := f.apply_symm_apply _
    rw [t z r i,w] at l
    exact l
  constructor
  · intro v a
    rw [identify E L h u Q (p.trans_lt r)] at a
    exact f.injective ((Move (first P) γ).injective ((j v).trans (fixes E L h γ g a).symm))
  intro v
  rw [identify E L h u Q (p.trans_lt r)]
  have a:=difference E L h γ (f (v ᵥ* u.Y.M))
  change Move (first P) γ _-_∈_ at a
  rw [j v] at a
  change f (v ᵥ* u.Y.M-v)∈(M _).W 0
  rw [map_sub,←neg_sub]
  exact Submodule.neg_mem _ a

open Exponential (turn)
open BoundaryDisc (power)
include q in
theorem residue :
    (∀v∈u.Limit Q (W M 1),v ᵥ* Q.B=0) ∧
    (∀v,v ᵥ* Q.B∈u.Limit Q (W M 0)) := by
  obtain ⟨a,l⟩:=deck E L b q h u Q
  refine ⟨fun v t=>(CompactRows.covered Q (a v t)).1,fun v=>?_⟩
  let k:=turn⁻¹ • (v ᵥ* u.Y.M-v)
  have m:k∈u.Limit Q (W M 0):=Submodule.smul_mem _ _ (l v)
  have n:k∈u.Limit Q (W M 1):=by
    rw [identify E L h u Q Hodge.i_upper] at m ⊢
    exact Submodule.comap_mono ((M (u.cover.p Complex.I)).up (show (0:ℤ)≤1 by decide)) m
  have s:=a k n
  have w:v ᵥ* u.Y.M=v+turn • k:=by
    rw [show turn • k=v ᵥ* u.Y.M-v from smul_inv_smul₀ PuncturePeriods.turn_ne _]
    abel
  have f:v ᵥ* power Q.B turn=v+turn • ((e:ℂ) • k):=by
    rw [Q.deck];exact DeligneLinearLog.iterate w s e
  have g:((e:ℂ) • k) ᵥ* power Q.B turn=(e:ℂ) • k:=by
    rw [smul_vecMul,(CompactRows.covered Q s).2]
  rw [(DeligneLinearLog.linear BoundaryLattice.zero_separate (mem_singleton _) Q.labels f g).1]
  exact Submodule.smul_mem _ _ m
end SharpPeriods.DeligneMarkedOpenLimits


end

/-! ## The mixed systems of logarithmic marked curves satisfy both disc tests -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedOpenLimits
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

open DeligneMarkedOpenVariation (low down up parallel flat_part zero_loop difference realized)
open CompactRows (High value Move)
open Matrix
open Hodge (Vec)
open DeligneSystems (Identifies index Admissible)
variable {d : ℤ} {D : PerversePeriods.Realization (first P) d} {c : ℝ}
    (u : BoundaryInvariance.Frame D c) {e : ℕ} {he : 0<e} (Q : u.Chart he {0})
theorem lowers {V:Type} [AddCommGroup V] [Module ℂ V] (N:Module.End ℂ V)
    (J:Fin 4→Submodule ℂ V) (w:Monotone J) (m:∀v∈J 2,N v=0) (r:∀v,N v∈J 1) :
    AdmissibleGraded.Drops N J (fun i:Fin 3=>index 0 i) := by
  intro i v hv
  change N v ∈AdmissibleGraded.level J (fun i:Fin 3=>index 0 i) (index 0 i-2)
  fin_cases i
  · rw [m v (w (show (1:Fin 4)≤2 by decide) hv)];exact Submodule.zero_mem _
  · rw [m v hv];exact Submodule.zero_mem _
  exact Submodule.mem_iSup_of_mem (0:Fin 3) (Submodule.mem_iSup_of_mem (show (0:ℤ)≤0 by decide) (r v))

variable {T : MixedFlags.System (first P) 3 (index 0)}
include q in
theorem relative (t : Identifies M 0 3 T) (a : MixedFlags.Accepted T D) :
    ∃ Z,BoundaryTransport.R D u.C u.A u.Y T Q Z := by
  let J:=BoundaryTransport.W D u.C u.A u.Y T Q
  have j (i:Fin 3) : J i.succ=u.Limit Q (W M (index 0 i)) := by
    change u.Limit Q (T.W i.succ)=_
    rw [t.1]
    apply congrArg (u.Limit Q)
    exact funext fun x=>DeligneSystems.upper _ _ _ x i
  have k := BoundaryConnection.chain T D a _ _ Q
  obtain ⟨p,l⟩:=residue E L b q h u Q
  have j₁:J 2 = u.Limit Q (W M 1):=j 1
  have j₀:J 1 = u.Limit Q (W M 0):=j 0
  rw [←j₁] at p
  rw [←j₀] at l
  exact ⟨_,AdmissibleGraded.relative k (lowers Q.B.vecMulLinear J k.weights p l)⟩

include q in
theorem tests (t : Identifies M 0 3 T) (a : MixedFlags.Accepted T D) : BoundaryMixed.Both T D := by

  intro r f hf
  obtain ⟨C,A,g⟩ := BoundaryMixed.chart D.image hf
  obtain ⟨c,s,⟨Y⟩⟩ := ((CurveTest.small A.analytic).and (BoundaryRegular.solutions A C.t (C.matrix D.image.F))).exists
  let u : BoundaryInvariance.Frame D c := ⟨C,⟨A,s⟩,Y⟩
  obtain ⟨Q⟩ := u.uniform
  exact ⟨(BoundaryInvariance.local_test T a a C A f g).mpr
    ((BoundaryMixed.unipotent T D C A a Q).mpr (compatible E L b q h u Q t a)),
    (BoundaryTransport.all D C u.A Y T a Q f g).1.mpr (relative E L b q h u Q t a)⟩

include q in
theorem admissible : Admissible M 0 3 := by
  obtain ⟨T,k,t⟩ := realized E L b q h
  exact ⟨T,k,fun _ D => ⟨t _ D,tests E L b q h k (t _ D)⟩⟩

def Claims:=∀{S:Space} [Smooth S.hom] {P:Pair S} {n:ℕ}
  {U:Space} (E:Compactification U) [T2Space (Point U)] (L:CompactMotion.Marking P.space (points U) n)
  (b:Fin n→(S⟶U)) (_:∀j x,L.mark j x=along (b j) x) (h:Isomorphism L),
    Admissible (family E L h) 0 3
theorem verified:Claims:=@admissible

end SharpPeriods.DeligneMarkedOpenLimits
