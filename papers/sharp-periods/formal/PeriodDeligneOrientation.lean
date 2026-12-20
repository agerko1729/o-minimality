module

public import PeriodDeligneSystems

@[expose] public section

/-! # Continuous variation of algebraic sections in horizontal coordinates -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrientation
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems HodgeBundles
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

open AlgebraicBundle (Op)
variable (D:Image P) (L:AlgebraicBundle.Local D.F) {x:Schemes.Point S} (hx:x∈L.O)
include hx in
theorem continuous (U:Op S) (hu:x∈Op.locus U) (t:Op.sections U D.M) :
    ContinuousAt (Flat.read L t) x := by
  obtain ⟨C,hC⟩ := AlgebraicBundle.neighborhood D.M x
  obtain ⟨s,Y,b,_,u,_,_,z,_⟩ := C.near x hC _ univ_mem
  have f : ContinuousAt (C.coord s Y) x := continuousAt_pi.mpr fun i => by
    have q : (fun w => C.coord s Y w i) =ᶠ[𝓝 x]
        (fun w => Op.value C.U (C.t i) w-(C.part s).u Y.center i) :=
      ((Op.open_locus _).eventually_mem hC).mono fun _ ht => C.coord_eq s Y ht i
    exact ((Op.continuous _ _ hC).sub continuousAt_const).congr_of_eventuallyEq q
  have q := C.inverse s Y b z
  have g := HodgeFlags.period D L (C.probe s Y (u z.2.2.2)) (q.symm ▸ hx) (q.symm ▸ hu) t
  change AnalyticAt ℂ _ (C.coord s Y x) at g
  apply (g.continuousAt.comp f).congr_of_eventuallyEq
  filter_upwards [(C.open_region s Y b).eventually_mem z] with y hy
  exact congrArg (Flat.read L t) (C.inverse s Y b hy).symm

include hx in
theorem near : ∃ U∈𝓝 x,∀ y (γ:Path x y),(∀t,γ t∈U) →
    (travel (P:=P) γ).toLinearMap.comp (Flat.evaluate D.identify L x)=Flat.evaluate D.identify L y := by
  let b := Pi.basisFun ℂ (Fin L.r)
  have a (i:Fin L.r) : ∃U∈𝓝 x,P.space.Flat P.degree U (Flat.frame D.identify L (b i)) :=
    Flat.flat D.identify L hx (b i)
  choose U hU e using a
  refine ⟨{z|∀i,z∈U i},eventually_all.mpr hU,fun y γ hγ => b.ext fun i => ?_⟩
  exact (DeligneSystems.constant γ (e i) (fun t => hγ t i)).symm

theorem rank (Z:Flag P) (u:HodgeFlags.Step D Z) : ∀ᶠ y in 𝓝 x,MixedFlags.rank Z y=MixedFlags.rank Z x := by
  obtain ⟨C,hC,_,a⟩ := MixedFlags.constant_chart D Z (MixedFlags.locally_constant D Z u)
    (show Schemes.origin x∈⊤ from trivial)
  exact ((Op.open_locus C.U).eventually_mem hC).mono fun y hy => a y hy

end SharpPeriods.DeligneOrientation


end

/-! ## The highest nonvanishing Hodge step is locally a pure component -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrientation
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems HodgeBundles
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

section
variable {E:Type} [AddCommGroup E] [Module ℂ E] {n:ℕ} (A:Hodge.Decomposition.HodgeStructure E n)
theorem highest [Nontrivial E] : ∃i:Fin (n+1),A.H i≠⊥ ∧ A.pure.tail (i.val+1)=⊥ := by
  let s := Finset.univ.filter (fun i => A.H i≠⊥)
  have w : s.Nonempty := by
    by_contra! t
    have e : ∀i,A.H i=⊥ := by
      intro i
      by_contra u
      have a : i∈s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,u⟩
      rw [t] at a
      exact Finset.notMem_empty _ a
    exact top_ne_bot (A.spans.symm.trans (by simp only [e,iSup_bot]))
  let j := s.max' w
  refine ⟨j,(Finset.mem_filter.mp (s.max'_mem w)).2,bot_unique (iSup₂_le fun i a => ?_)⟩
  change A.H i≤⊥
  by_contra t
  have m : i∈s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => t e.le⟩
  have b : i.val≤j.val := s.le_max' _ m
  omega

theorem exact_step (i:Fin (n+1)) (e:A.pure.tail (i.val+1)=⊥) : A.pure.tail i.val=A.H i := by
  apply le_antisymm
  · refine iSup₂_le fun j a => ?_
    rcases eq_or_lt_of_le a with q|q
    · rw [Fin.ext q]
      exact le_rfl
    have v : A.H j≤A.pure.tail (i.val+1) := le_iSup₂ (f:=fun (j:Fin (n+1)) (_:i.val+1 ≤ j.val) => A.H j) j q
    exact (v.trans_eq e).trans bot_le
  exact le_iSup₂ (f:=fun (j:Fin (n+1)) (_:i.val ≤ j.val) => A.H j) i le_rfl

theorem vanishing (U T:Submodule ℂ E) (G:ℤ→Submodule ℂ E) (p:ℤ) :
    DeligneLayers.filtration U T G p=⊥ ↔ T⊓G p≤U := by
  constructor
  · intro a x hx
    change (⟨x,hx.1⟩:T) ∈ RationalHodge.low U T
    exact (Submodule.Quotient.mk_eq_zero _).mp
      (show DeligneLayers.projection U T ⟨x,hx.1⟩=0 from a.le ⟨_,hx.2,rfl⟩)
  intro a
  refine bot_unique ?_
  rintro _ ⟨t,ht,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr (a ⟨t.prop,ht⟩)
end

abbrev step (x:Schemes.Point S) := DeligneLayers.filtration (lo M d l x j) (hi M d l x j) (M x).F
theorem identified (x:Schemes.Point S) (t:ℕ) (e:t≤depth d l j+1) :
    step (M:=M) (d:=d) j x t=(B x j).H.pure.tail t := by
  rw [step,(B x j).steps,show MixedStrictness.level (depth d l j) 0 t=t by unfold MixedStrictness.level;omega]

include h in
theorem persists {x:Schemes.Point S} (p:ℤ) (a:step (M:=M) (d:=d) j x p=⊥) :
    ∀ᶠ y in 𝓝 x,step (M:=M) (d:=d) j y p=⊥ := by
  let D := PerversePeriods.canonical P 0
  let w := fun i => W M (slot d l i)⊓F M p
  have t (i) : ∀ᶠ y in 𝓝 x,MixedFlags.rank (w i) y=MixedFlags.rank (w i) x :=
    rank D.image (w i) (h.joint 0 D _ _).1
  have u (y) : w j.castSucc y≤w j.succ y := inf_le_inf_right _ ((M y).up (monotone d l (show j.castSucc≤j.succ by exact Nat.le_succ j.val)))
  have e : w j.castSucc x=w j.succ x :=
    le_antisymm (u x) (le_inf ((vanishing ..).mp a) inf_le_right)
  filter_upwards [t j.castSucc,t j.succ] with y b c
  have := MixedFlags.finite P y
  have e' := Submodule.eq_of_le_of_finrank_eq (u y) (b.trans ((congrArg (fun z:Submodule ℂ (V P x) => Module.finrank ℂ z) e).trans c.symm))
  exact (vanishing ..).mpr (e'.ge.trans inf_le_left)

end SharpPeriods.DeligneOrientation


end

/-! ## Positivity distinguishes the two possible signs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrientation
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems HodgeBundles
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

section
variable {E:Type} [AddCommGroup E] [Module ℂ E] {n r:ℕ}
  (A:Hodge.Decomposition.HodgeStructure E n) (p:Fin (n+1))
abbrev score (a:E) := Complex.I^(2*(p.val:ℤ)-n)*A.B a (A.conjugate a)
theorem positive (a:E) (e:a∈A.H p) (t:a≠0) : 0<(score A p a).re :=
  (Complex.pos_iff.mp (A.positive p a e t)).1
theorem analytic_frame (f:Hodge.Vec r→ₗ[ℂ]E) : Continuous (fun t => (score A p (f t)).re) := by
  let b := Pi.basisFun ℂ (Fin r)
  have e (z:Hodge.Vec r) : A.B (f z) (A.conjugate (f z))=
      ∑j,star (z j) * ∑i,z i * A.B (f (b i)) (A.conjugate (f (b j))) := by
    have c : z=∑i,z i • b i := by simpa only [b,Pi.basisFun_repr] using (b.sum_repr z).symm
    conv_lhs => rw [c]
    simp only [map_sum,map_smul,map_smulₛₗ,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,starRingEnd_apply]
  simp only [score,e]
  fun_prop
end

variable {x y:Schemes.Point S} (γ:Path x y)
def Signed := Preserves h γ j B ∨
  ∀a b:space M d x j,(B y j).H.B (act h γ j a) (act h γ j b)= - (B x j).H.B a b
theorem select (e:Signed h B j γ) (p:Fin (depth d l j+1)) (a:space M d x j)
    (t:0<(score (B x j).H p a).re) (u:act h γ j a ∈ (B y j).H.H p) : Preserves h γ j B := by
  rcases e with e|e
  · exact e
  have v : a≠0 := by rintro rfl;simp [score] at t
  have w := positive (B y j).H p _ u ((act h γ j).map_ne_zero_iff.mpr v)
  rw [score,DeligneSystems.real h γ j B,e,mul_neg,Complex.neg_re] at w
  exact (not_lt_of_ge (neg_nonpos.mpr t.le) w).elim

end SharpPeriods.DeligneOrientation


end

/-! ## Hodge positivity fixes the sign along nearby paths -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrientation
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems HodgeBundles
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

open AlgebraicBundle (Op)
abbrev projection (x:Schemes.Point S) := DeligneLayers.projection (lo M d l x j) (hi M d l x j)

theorem nearby (x:Schemes.Point S) :
    ∃O∈𝓝 x,∀ᶠ y in 𝓝 x,∀γ:Path x y,(∀t,γ t∈O) → Signed h B j γ → Preserves h γ j B := by
  rcases subsingleton_or_nontrivial (space M d x j) with w|w
  · refine ⟨univ,univ_mem,Eventually.of_forall fun y γ _ _ a b => ?_⟩
    rw [w.elim a 0,map_zero,map_zero,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
  obtain ⟨p,hp,ep⟩ := highest (B x j).H
  obtain ⟨a,ha,hz⟩ := (Submodule.ne_bot_iff _).mp hp
  have hp' (z:Schemes.Point S) (s:(B z j).H.pure.tail (p.val+1)=⊥) :
      step (M:=M) (d:=d) j z p.val=(B z j).H.H p :=
    (identified B j z p.val p.isLt.le).trans (exact_step _ p s)
  have eq := persists h j ((p.val+1:ℕ):ℤ) ((identified B j x _ (by omega)).trans ep)
  have hex : a∈step (M:=M) (d:=d) j x p.val := (hp' x ep).ge ha
  obtain ⟨u,hu,e⟩ := hex
  let D := PerversePeriods.canonical P 0
  obtain ⟨C,hC⟩ := AlgebraicBundle.neighborhood D.M x
  obtain ⟨L,hL,_⟩ := AlgebraicBundle.solutions D.image.F x univ_mem
  obtain ⟨O,hO,wO⟩ := near D.image L hL
  let Z := W M (slot d l j.succ)⊓F M p.val
  have us : u.val∈Z x := ⟨u.prop,hu⟩
  obtain ⟨s,hs,se⟩ := MixedFlags.generated D.image Z (h.joint 0 D _ _).1 x C.U hC _ us
  let f := Flat.read L s
  have ev (y:Schemes.Point S) (hy:y∈L.O) (hc:y∈Op.locus C.U) :
      Flat.evaluate D.image.identify L y (f y)=MixedFlags.read D.image y hc s :=
    (Flat.reading _ _ hy _).trans (MixedFlags.value D.image hc s).symm
  obtain ⟨q,hq⟩ := (projection (M:=M) (d:=d) j x).exists_extend
  have qr (t:hi M d l x j) : q t.val=projection j x t := LinearMap.congr_fun hq t
  let T := q.comp (Flat.evaluate D.image.identify L x)
  have ez : T (f x)=a := by
    rw [show T (f x)=q (Flat.evaluate D.image.identify L x (f x)) from rfl,ev x hL hC,se,qr]
    exact e
  have pu : ∀ᶠ y in 𝓝 x,0<(score (B x j).H p (T (f y))).re := by
    let g := fun y => (score (B x j).H p (T (f y))).re
    have hg : ContinuousAt g x := (analytic_frame (B x j).H p T).continuousAt.comp (continuous D.image L hL C.U hC s)
    have a' : 0<g x := by unfold g;rw [ez];exact positive _ _ _ ha hz
    exact hg.eventually (eventually_gt_nhds a')
  refine ⟨O,hO,?_⟩
  filter_upwards [L.opened.eventually_mem hL,(Op.open_locus _).eventually_mem hC,eq,pu] with y hy hc hpY haY
  intro γ hγ r
  refine select h B j γ r p (T (f y)) haY ?_
  have b := (MixedFlags.mem _ _).mp hs y hc
  let v := Flat.evaluate D.image.identify L x (f y)
  have w : travel (P:=P) γ v=MixedFlags.read D.image y hc s :=
    (LinearMap.congr_fun (wO y γ hγ) (f y)).trans (ev y hy hc)
  have t : v∈hi M d l x j := (moves h γ j.succ v).mp (w.symm ▸ b.1)
  rw [←hp' y ((identified B j y _ (by omega)).symm.trans hpY)]
  change act h γ j (q v)∈_
  rw [show q v=projection j x ⟨v,t⟩ from qr ⟨v,t⟩]
  have u' : travel (P:=P) γ v∈(M y).F p.val := w.symm ▸ b.2
  exact ⟨⟨_,(moves h γ j.succ v).mpr t⟩,u',rfl⟩

end SharpPeriods.DeligneOrientation


end

/-! ## Parallelism follows from invariance up to sign -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrientation
open CategoryTheory AlgebraicGeometry GeometricPeriods DeligneGeometry Filter
open MixedComparison (V)
open RationalHodge (Agrees)
open HodgeWeights (Flag)
open DeligneStrata (Structure Variation W F)
open DeligneLayers (Layer)
open DeligneSystems HodgeBundles
open scoped Schemes Topology AlgebraicGeometry ComplexOrder
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S}
  {M:Structure P} {d l:ℕ} (h:Variation M) (B:Layers M d l) (j:Fin l)

def Unoriented := ∀j (x y:Schemes.Point S) (γ:Path x y),Signed h B j γ
def Local := ∀j (x:Schemes.Point S) U,U∈𝓝 x→
  ∀ᶠ y in 𝓝 x,∃γ:Path x y,(∀t,γ t∈U) ∧ Signed h B j γ

theorem local_sign (v:Unoriented h B) : Local h B := by
  intro i x U e
  filter_upwards [(RelativeBetti.contracts_scheme S).joins x U e] with y hy
  obtain ⟨γ,hγ⟩ := hy
  exact ⟨γ,hγ,v i x y γ⟩

theorem flat (v:Local h B) : DeligneSystems.Flat B := by
  rintro i s a ⟨U,hU,ha⟩ b ⟨T,hT,hb⟩ va vb
  obtain ⟨O,ho,g⟩ := nearby h B i s
  filter_upwards [g,v i s _ (inter_mem ho (inter_mem hU hT))] with t ht hs
  obtain ⟨γ,x,q⟩ := hs
  rw [constant γ ha (fun r => (x r).2.1),constant γ hb (fun r => (x r).2.2)]
  exact preserves h γ i B (ht γ (fun r => (x r).1) q) ⟨a s,va⟩ ⟨b s,vb⟩
theorem criterion (s:Span M d l) : Local h B ↔ Invariant h B :=
  ⟨fun t => invariant h B s (flat h B t),fun t => local_sign h B (fun i x y γ => Or.inl (t i x y γ))⟩
theorem realizes (s:Span M d l) (v:Unoriented h B) : Realized M d l :=
  DeligneSystems.realizes h B s (flat h B (local_sign h B v))

structure Claims : Prop where
  criterion : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} {M:Structure P} {d l:ℕ}
    (h:Variation M) (B:Layers M d l),Span M d l → (Local h B ↔ Invariant h B)
  realizes : ∀{S:Schemes.Space} [Smooth S.hom] {P:Pair S} {M:Structure P} {d l:ℕ}
    (h:Variation M) (B:Layers M d l),Span M d l → Unoriented h B → Realized M d l
theorem verified : Claims := ⟨@criterion,@realizes⟩

end SharpPeriods.DeligneOrientation
