module

public import PeriodMixedFlags.Indexed

@[expose] public section

/-! # Algebraic sections of constant independent rank generate a subbundle -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVariation
open Filter CategoryTheory AlgebraicGeometry
open scoped Schemes AlgebraicGeometry Topology
open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open HodgeWeights (Flag)
open MixedFlags (read sections)
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S} (D:Image P) {r:ℕ}
  (a:Fin r → Γ(D.M,⊤))

abbrev values (x:Schemes.Point S) := fun i => D.identify.sectionClass (a i) x
def span : Flag P := fun x => Submodule.span ℂ (range (values D a x))
def Frame : Prop := ∀x,LinearIndependent ℂ (values D a x)
abbrev atOpen (U:Op S) (i:Fin r) := Stalk.cut D.M (show U.val ≤ ⊤ from le_top) (a i)

theorem cut (U:Op S) {x:Schemes.Point S} (hx:Schemes.origin x ∈ U.val) (i:Fin r) :
    read D x hx (atOpen D a U i)=values D a x i :=
  (MixedFlags.cut D le_top hx _).trans (MixedFlags.value ..)

theorem generated : MixedFlags.Generated D (span D a) := by
  intro x U hx v hv
  change v∈Submodule.span ℂ (range (values D a x)) at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    refine ⟨atOpen D a U i,(MixedFlags.mem D _).mpr ?_,cut D a U hx i⟩
    intro y hy
    rw [cut D a U hy]
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add x y _ _ a b =>
    obtain ⟨s,hs,rfl⟩ := a
    obtain ⟨t,ht,rfl⟩ := b
    exact ⟨s+t,Submodule.add_mem _ hs ht,map_add _ _ _⟩
  | smul c z _ b =>
    obtain ⟨s,hs,rfl⟩ := b
    refine ⟨algebraMap ℂ (Op.ring U) c • s,Submodule.smul_mem _ _ hs,?_⟩
    rw [MixedFlags.scalar,MixedFlags.constant]

theorem step (h:Frame D a) : HodgeFlags.Step D (span D a) := by
  apply MixedFlags.algebraic D _ (generated D a)
  exact fun x => Eventually.of_forall fun y => (finrank_span_eq_card (h y)).trans (finrank_span_eq_card (h x)).symm

theorem parallel (W:Flag P) (hs:HodgeFlags.Step D W) (hl:HodgeFlags.Transverse D W W) :
    Hodge.Parallel P.germs (fun x v => v∈W x) := by
  let Y := HodgeFlags.part D W hs
  have he := HodgeFlags.realizes D W hs
  have hp := Map.parallel (HodgeFlags.lowers D W W Y Y hl he he) D.identify
  rw [←show Y.space D.identify=W from funext he]
  exact hp

end SharpPeriods.DeligneVariation


end

/-! ## Transversality of an algebraic moving frame -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneVariation
open Filter CategoryTheory AlgebraicGeometry
open scoped Schemes AlgebraicGeometry Topology
open AlgebraicBundle GeometricPeriods HodgeBundles HodgeComparison
open HodgeWeights (Flag)
open MixedFlags (read sections)
variable {S:Schemes.Space} [Smooth S.hom] {P:Pair S} (D:Image P) {r:ℕ}
  (a:Fin r → Γ(D.M,⊤))

variable (L:AlgebraicBundle.Local D.F) (U:Op S)
abbrev columns (x:Schemes.Point S) := Flat.columns r L.r (fun i => Flat.read L (atOpen D a U i) x)

theorem evaluates {x:Schemes.Point S} (hx:x∈L.O) (hu:x∈Op.locus U) :
    (Flat.evaluate D.identify L x).comp (columns D a L U x).toLinearMap=
      (Pi.basisFun ℂ (Fin r)).constr ℂ (values D a x) := by
  apply (Pi.basisFun ℂ (Fin r)).ext
  intro i
  change Flat.evaluate D.identify L x (columns D a L U x _)=_
  rw [columns,Flat.column,Flat.reading D.identify L hx,Module.Basis.constr_basis]
  exact (MixedFlags.value D hu _).symm.trans (cut D a U hu i)

theorem independent {x:Schemes.Point S} (hx:x∈L.O) (hu:x∈Op.locus U) (h:Frame D a) :
    Injective (columns D a L U x) := by
  have p : Injective ((Pi.basisFun ℂ (Fin r)).constr ℂ (values D a x)) := by
    apply LinearMap.injective_of_linearIndependent (Pi.basisFun ℂ (Fin r)).span_eq
    rw [show _ ∘ (Pi.basisFun ℂ (Fin r))=values D a x from funext fun i =>
      (Pi.basisFun ℂ (Fin r)).constr_basis ℂ _ i]
    exact h x
  rw [←evaluates D a L U hx hu] at p
  exact fun _ _ e => p (congrArg (Flat.evaluate D.identify L x) e)

theorem image {x:Schemes.Point S} (hx:x∈L.O) (hu:x∈Op.locus U) (v:Hodge.Vec L.r)
    (h:Flat.evaluate D.identify L x v∈span D a x) : v∈(columns D a L U x).toLinearMap.range := by
  have p : Injective (Flat.evaluate D.identify L x) := by rw [Flat.equiv _ _ hx];exact (D.identify.coframe _).injective
  rw [span,←(Pi.basisFun ℂ (Fin r)).constr_range ℂ,←evaluates D a L U hx hu] at h
  obtain ⟨w,hw⟩ := h
  exact ⟨w,p hw⟩

def Lowers (T:Flag P) := ∀ (U:Op S) (δ:Derivation ℂ (Op.ring U) (Op.ring U)) i,
  (D.F.affine U).apply δ (atOpen D a U i) ∈ sections D T U.val

theorem transverse (T:Flag P) (h:Frame D a) (he:span D a ≤ T) (hg:Lowers D a T) :
    HodgeFlags.Transverse D (span D a) T := by
  intro K n p z hp hl u hu hm w
  obtain ⟨C,hx,_⟩ := Flat.joint D.M D.M (p z)
  let s := atOpen D a C.U
  let v := fun y i => Flat.read K (s i) (p y)
  have hr : ∀ᶠ y in 𝓝 z,u y∈(HodgeFlags.present v y).toLinearMap.range := by
    filter_upwards [hm,hp.continuous.eventually (K.opened.eventually_mem hl),
      hp.continuous.eventually ((Op.open_locus _).eventually_mem hx)] with y hy hK hC
    exact image D a K C.U hK hC _ hy
  let Y := Flat.pull D.identify K (p z) (T (p z))
  refine HodgeFlags.tangent_span v (fun i => HodgeFlags.period D K hp hl hx (s i))
    (independent D a K C.U hl hx h) u hu hr w Y ?_ ?_
  · intro i
    change Flat.evaluate D.identify K _ (Flat.read K (s i) _) ∈ T _
    rw [Flat.reading _ _ hl,←MixedFlags.value D hx,show read D _ hx (s i)=_ from cut D a C.U hx i]
    exact he _ (Submodule.subset_span ⟨i,rfl⟩)
  intro i
  obtain ⟨δ,hδ⟩ := C.tangent_exists hp hx w
  change Flat.evaluate D.identify K _ (fderiv ℂ (Flat.read K (s i) ∘ p) z w)∈T _
  rw [HodgeFlags.derivative D K hp hl hx _ hδ,Flat.reading _ _ hl,←MixedFlags.value D hx]
  exact (MixedFlags.mem D T).mp (hg C.U δ i) _ hx

structure Claims : Prop where
  frame : ∀ {S:Schemes.Space} [Smooth S.hom] {P:Pair S} (D:Image P) {r:ℕ}
    (a:Fin r → Γ(D.M,⊤)) (T:Flag P),Frame D a → span D a≤T → Lowers D a T →
      HodgeFlags.Step D (span D a) ∧ HodgeFlags.Transverse D (span D a) T
  stable : ∀ {S:Schemes.Space} [Smooth S.hom] {P:Pair S} (D:Image P) (W:Flag P),
    HodgeFlags.Step D W → HodgeFlags.Transverse D W W → Hodge.Parallel P.germs (fun x v => v∈W x)
theorem verified : Claims := ⟨fun D _ a T h e l => ⟨step D a h,transverse D a T h e l⟩,parallel⟩

end SharpPeriods.DeligneVariation
