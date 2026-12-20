module

public import PeriodDeligneRational

@[expose] public section

/-! # Augmenting a finite singular cochain diagram -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAugmentation
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open CategoryTheory Cycles.Chains
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel)
    {X : TopCat.{0}} (q : ∀i,C(D.X i,X))

abbrev singular (X : Type) [TopologicalSpace X] := (Cochains.all X).total

def grade (X : Type) [TopologicalSpace X] : Grade (singular X) where
  part := Series.cut 0
  idem := Series.idem 0
  succ := Series.up (Cochains.all X).d (fun _ => rfl) (fun u v n e => by
    funext a
    change ∑ j:Fin (n+2),sign j*u n _=∑ j:Fin (n+2), sign j*v n _
    rw [e]) 0
  zero := Series.nil (Cochains.all X).d (fun _ => rfl) 0

def cochain : (singular X).E →ₗ[ℂ] (Evaluation.complex D h).E :=
  LinearMap.pi fun i => if G.level i=0 then (Cochains.global (q i)).f else 0

theorem bottom (x) (i) (p : G.level i=0) :
    cochain h q x i=(Cochains.global (q i)).f x := by
  change (if G.level i=0 then (Cochains.global (q i)).f else 0) x=_
  rw [ite_eq_left p]

theorem above (x) (i) (p : G.level i≠0) : cochain h q x i=0 := by
  change (if G.level i=0 then (Cochains.global (q i)).f else 0) x=_
  rw [ite_eq_right p];rfl

def Augmented := ∀j,G.level j=1 → Nonempty (D.X j) →
    ∑i,∑e:G.Edge i j,G.weight i j e • atom ((q i).comp (D.map i j e))=0

theorem vertical (x) : ((full D).block h).d (cochain h q x)=cochain h q ((singular X).d x) := by
  funext j
  rw [Block.vert]
  by_cases p:G.level j=0
  · rw [bottom h q x j p,bottom h q _ j p,show G.sign j=1 by simp [Diagram.Shape.sign,p],one_smul]
    exact (Cochains.global (q j)).chain x
  rw [above h q x j p,above h q _ j p,map_zero,smul_zero]

theorem horizontal (a : Augmented q) (x) : ((full D).block h).h (cochain h q x)=0 := by
  funext j
  by_cases t:Nonempty (D.X j)
  swap
  · funext n σ
    exact (t ⟨σ.val (Convexity.StdSimplex.single (0:Fin (n+1)))⟩).elim
  rw [Block.horiz,Pi.zero_apply]
  by_cases p:G.level j=1
  · let u := Cycles.Chains.extend (fun t:C(D.X j,X) => (Cochains.global t).f x)
    have z := congrArg u (a j p t)
    simp only [u,map_sum,map_smul,extend_atom,map_zero] at z
    refine Eq.trans ?_ z
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    rw [bottom h q x i (by have := G.order i j e;omega)]
    rfl
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun e _ => ?_
  rw [above h q x i (by have := G.order i j e;omega),map_zero,smul_zero]

def map (a : Augmented q) : Map (singular X) (Evaluation.complex D h) where
  f := cochain h q
  chain x := by
    change ((full D).block h).d _ + ((full D).block h).h _=_
    rw [vertical,horizontal h q a,add_zero]

theorem preserve (a : Augmented q) : (grade X).Preserves (Evaluation.P D h) (map h q a) := by
  intro k x
  funext i
  change Series.cut (G.level i) k (cochain h q x i)=cochain h q ((grade X).part k x) i
  by_cases p:G.level i=0
  · rw [bottom h q _ i p,bottom h q _ i p,p]
    exact (Series.diagonal (Cochains.global (q i)).f (fun u v _ e => by
      funext σ; exact congrFun e _) 0 k x).symm
  rw [above h q _ i p,above h q _ i p,map_zero]

end SharpPeriods.DeligneAugmentation


end

/-! ## Evaluation on the augmented cycle -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAugmentation
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open CategoryTheory Cycles.Chains
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel)
    {X : TopCat.{0}} (q : ∀i,C(D.X i,X))

abbrev project := Hyperdescent.Pair.project D q
theorem eval (v) (k) {x : D.Total} (hx : x∈D.grade k) :
    Evaluation.value h k (cochain h q v) x=(Cochains.all X).eval v k (project q k x) := by
  rw [Evaluation.evaluate,Finset.sum_eq_single k]
  · change _=(Cochains.all X).eval v k (∑i,mapping (q i) k (x k i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases p:G.level i=0
    · unfold Evaluation.cochain
      rw [bottom h q v i p,Cochains.global_eval]
    rw [hx k i (by omega),map_zero,map_zero,map_zero]
  · intro n _ hn
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases p:G.level i=0
    · rw [hx n i (by omega),map_zero]
    unfold Evaluation.cochain
    rw [above h q v i p,Cochains.Kind.zero_eval,LinearMap.zero_apply]
  exact fun e => (e (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim

variable (a : Augmented q) {k : ℕ} (u : Hyperdescent.Pair.Resolves D ∅ q k)

def pairing := (DeligneRational.comparison h u).toLinearMap.comp ((preserve h q a).map k)

theorem formula (x : (singular X).Z) (z : D.cycles k) :
    pairing h q a u ((grade X).at' k ((singular X).cls x))
      (u.linear (D.classOf k z)) = (Cochains.all X).eval x.val k (project q k z.val) := by
  unfold pairing
  rw [LinearMap.comp_apply,Grade.Preserves.comm,Map.cls]
  exact (DeligneRational.computation h u ((map h q a).z x) z).trans (eval h q x.val k z.prop.1)

theorem pairing_eq (x : (singular X).Z) {z : Chain X k} {v : H (∅:Set X) k}
    (hz : Represents ∅ k z v) :
    pairing h q a u ((grade X).at' k ((singular X).cls x)) v=(Cochains.all X).eval x.val k z := by
  obtain ⟨y,rfl⟩ := u.linear.surjective v
  obtain ⟨b,rfl⟩ := Evaluation.onto D k y
  rw [formula]
  have he : residue ∅ k (project q k b.val-z)=0 := by
    rw [map_sub,(u.represents b).trans hz.symm,sub_self]
  obtain ⟨c,hc⟩ := (Cochains.bounds_iff _).mp he
  rw [← sub_eq_zero,← map_sub,hc]
  exact ((Cochains.all X).kernel _).mp x.prop _ _ (Cochains.all_mem _)

theorem injective : Injective (pairing h q a u) := by
  refine LinearMap.ker_eq_bot.mp (bot_unique ?_)
  intro v hv
  obtain ⟨z,hz⟩ := (singular X).onto v.val
  have ew : (grade X).at' k ((singular X).cls z)=v := by rw [hz,Grade.fixes]
  rw [←ew] at hv ⊢
  apply Subtype.ext
  apply ((singular X).exact ((grade X).z k z)).mpr
  refine ((Cochains.all X).range_iff _).mpr fun n c _ hc => ?_
  by_cases e:n=k
  · subst n
    obtain ⟨w,hw⟩ := ((Cochains.cycle_iff _).mpr hc).represents
    have t : (Cochains.all X).eval z.val k c=0 := (pairing_eq h q a u z hw).symm.trans
      (LinearMap.congr_fun hv w)
    refine Eq.trans ?_ t
    apply supported_ext _ (Cochains.all_mem c)
    intro σ hσ
    rw [Cochains.Kind.at_atom _ _ hσ,Cochains.Kind.at_atom _ _ hσ]
    change (if k+0=k then z.val k else 0) _=_
    rw [ite_eq_left (Nat.add_zero k)]
  change _=(0:Chain X n→ₗ[ℂ]ℂ) c
  apply supported_ext _ (Cochains.all_mem c)
  intro σ hσ
  rw [Cochains.Kind.at_atom _ _ hσ]
  change (if n+0=k then z.val n else 0) _=0
  rw [ite_eq_right (by omega)];rfl

end SharpPeriods.DeligneAugmentation


end

/-! ## The augmentation computes exactly the ordinary Kronecker pairing -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAugmentation
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open CategoryTheory Cycles.Chains
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel)
    {X : TopCat.{0}} (q : ∀i,C(D.X i,X))

variable (a : Augmented q) {k : ℕ} (u : Hyperdescent.Pair.Resolves D ∅ q k)
open RelativeBetti.Kronecker DeligneRational

theorem surjective : Surjective (pairing h q a u) := by
  intro y
  obtain ⟨w,rfl⟩ := onto _ _ y
  let g : ∀ n, Chain X n →ₗ[ℂ] ℂ := Pi.single k (w.val.comp (rel ∅ k))
  let x := (Cochains.all X).assign g
  have hx : x∈(singular X).Z := by
    refine ((Cochains.all X).kernel _).mpr fun n c _ => ?_
    rw [show x=(Cochains.all X).assign g from rfl,Cochains.Kind.assigned _ _ (Cochains.all_mem _)]
    by_cases t:n=k
    · subst n
      rw [show g k = w.val.comp (rel ∅ k) from Pi.single_eq_same ..]
      have e : Represents ∅ k (boundary X k c) 0 :=
        ((Cochains.bounds_iff _).mpr ⟨c,rfl⟩).trans (map_zero _).symm
      exact (evaluation ∅ k w e).symm.trans (map_zero _)
    rw [show g n = 0 from Pi.single_eq_of_ne t _,LinearMap.zero_apply]
  refine ⟨(grade X).at' k ((singular X).cls ⟨x,hx⟩),LinearMap.ext fun v => ?_⟩
  obtain ⟨z,hz⟩ := representative _ _ v
  rw [pairing_eq _ _ _ _ _ hz,evaluation ∅ k w hz]
  exact ((Cochains.all X).assigned _ (Cochains.all_mem z)).trans
    (LinearMap.congr_fun (show g k = w.val.comp (rel ∅ k) from Pi.single_eq_same ..) z)

include u in
theorem bijective : Bijective ((preserve h q a).map k) := by
  have s : Bijective (pairing h q a u) := ⟨injective h q a u,surjective h q a u⟩
  exact ⟨fun _ _ e => s.1 (congrArg (comparison h u) e),fun y => by
    obtain ⟨x,hx⟩ := s.2 (comparison h u y)
    exact ⟨x,(comparison h u).injective hx⟩⟩

def kronecker := LinearEquiv.ofBijective (pairing h q a u) ⟨injective h q a u,surjective h q a u⟩

theorem independent {J : Diagram.Shape} {T : Diagram.System J} (c : T.Cancel)
    (f : ∀i,C(T.X i,X)) (b : Augmented f) (r : Hyperdescent.Pair.Resolves T ∅ f k) :
    kronecker h q a u=kronecker c f b r := by
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,he⟩ := (singular X).onto x.val
  rw [←(grade X).fixes k x,←he]
  apply LinearMap.ext
  intro v
  obtain ⟨l,hl⟩ := representative _ _ v
  exact (pairing_eq _ _ _ _ _ hl).trans (pairing_eq _ _ _ _ _ hl).symm

end SharpPeriods.DeligneAugmentation


end

/-! ## Reality of the augmentation and its inverse -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAugmentation
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open CategoryTheory Cycles.Chains
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel)
    {X : TopCat.{0}} (q : ∀i,C(D.X i,X))

open DeligneColumns
section
variable {B E : System} {P : Grade B} {Q : Grade E}
    {U : Levels P} {W : Levels Q} {J : Conjugation B.E} {K : Conjugation E.E}
    (j : Levels.Filtered U U J.bar) (l : Levels.Filtered W W K.bar)
    {m n : ℕ} (s : (U.W m).v=⊤) (t : (W.W n).v=⊤)
    {p : Map B E} (e : P.Preserves Q p) (b : J.Real K p.f)

include b in
theorem equivariant (k : ℕ) :
    (Levels.conjugation (Levels.induced J j) s k).Real
      (Levels.conjugation (Levels.induced K l) t k) (e.map k) := by
  intro v
  obtain ⟨x,hx⟩ := B.onto v.val
  rw [←P.fixes k v,←hx,real_cycle,e.comm,e.comm,p.cls,p.cls,real_cycle]
  exact congrArg _ (congrArg _ (Subtype.ext (b _)))
end

abbrev coeff (X : Type) [TopologicalSpace X] := coefficient (Cochains.all X)
theorem real_grade (X : Type) [TopologicalSpace X] :
    Levels.Filtered (alone (grade X) 0) (alone (grade X) 0) (coeff X).bar :=
  filtered 0 _ (coefficient_diff _) (by
    intro k x
    funext n σ
    change (if n+0=k then (fun a => star (x n a)) else 0) σ = star ((if n+0=k then x n else 0) σ)
    by_cases e:n=k <;> simp [e])

def starOrdinary (X : Type) [TopologicalSpace X] (k : ℕ) :=
  Levels.conjugation (Levels.induced (coeff X) (real_grade X)) (DeligneColumns.above _ 0) k

variable (a : Augmented q)
theorem comm : (coeff X).Real (DeligneDiagram.conjugation (coefficients (full D) h)) (map h q a).f := by
  intro x
  funext i
  change cochain h q ((coeff X).bar x) i=(coeff (D.X i)).bar (cochain h q x i)
  by_cases p:G.level i=0
  · rw [bottom h q _ i p,bottom h q _ i p];rfl
  rw [above h q _ i p,above h q _ i p,map_zero]

theorem real (r : Real G) (k : ℕ) : (starOrdinary X k).Real (starSite (full D) h r k) ((preserve h q a).map k) :=
  equivariant _ (conjugates (full D) h r).total _ _ (preserve h q a) (comm h q a) k

variable {k : ℕ} (u : Hyperdescent.Pair.Resolves D ∅ q k)
  [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair (∅:Set X)) k)]
theorem lattice (r : DeligneRational.Defined G) :
    (starOrdinary X k).Real (Conjugation.lattice (RelativeBetti.full (Cycles.Transport.pair (∅:Set X)) k))
      (kronecker h q a u).toLinearMap :=
  fun x => (congrArg _ (real h q a r.real k x)).trans (DeligneRational.real h u r _)

end SharpPeriods.DeligneAugmentation


end

/-! ## Comparison for any resolving diagram in the indicated degree -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneAugmentation
open Deligne DeligneComplex DeligneDiagram AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open CategoryTheory Cycles.Chains
variable {G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel)
    {X : TopCat.{0}} (q : ∀i,C(D.X i,X))

structure Claims : Prop where
  comparison : ∀{G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) {X : TopCat.{0}}
    (q : ∀i,C(D.X i,X)) (a : Augmented q) {k : ℕ},Hyperdescent.Pair.Resolves D ∅ q k →
      Bijective ((preserve h q a).map k)
  value : ∀{G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) {X : TopCat.{0}}
    (q : ∀i,C(D.X i,X)) (a : Augmented q) {k : ℕ} (u : Hyperdescent.Pair.Resolves D ∅ q k)
    (x : (singular X).Z) {z : Chain X k} {v : H (∅:Set X) k},Represents ∅ k z v →
    kronecker h q a u ((grade X).at' k ((singular X).cls x)) v=(Cochains.all X).eval x.val k z
  reality : ∀{G : Diagram.Shape} {D : Diagram.System G} (h : D.Cancel) {X : TopCat.{0}}
    (q : ∀i,C(D.X i,X)) (a : Augmented q) {k : ℕ} (u : Hyperdescent.Pair.Resolves D ∅ q k)
    [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair (∅:Set X)) k)],DeligneRational.Defined G →
      (starOrdinary X k).Real (Conjugation.lattice (RelativeBetti.full (Cycles.Transport.pair (∅:Set X)) k))
        (kronecker h q a u).toLinearMap

theorem verified : Claims := ⟨@bijective,@pairing_eq,@lattice⟩

end SharpPeriods.DeligneAugmentation
