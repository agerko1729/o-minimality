module

public import PeriodDeligneNatural

@[expose] public section

/-! # Simplicial support and complementary restrictions of total cycles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthogonal
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneShift DeligneGridMap DeligneNatural Cycles.Chains
variable {G:Diagram.Shape} {D:Diagram.System G} (h:D.Cancel)

def keep (D:Diagram.System G) (I:Set G.Node) : D.Total →ₗ[ℂ] D.Total where
  toFun x n i := if i∈I then x n i else 0
  map_add' x y := by funext n i;by_cases t:i∈I <;> simp [t]
  map_smul' a x := by funext n i;by_cases t:i∈I <;> simp [t]

def Avoid (I:Set G.Node) (x:D.Total) := ∀n i,i∈I → x n i=0
theorem avoids (I:Set G.Node) (x:D.Total) : keep D I x=0 ↔ Avoid I x := by
  constructor
  · intro b n i hi
    have t := congrFun (congrFun b n) i
    change (if i∈I then x n i else 0)=0 at t
    rwa [ite_eq_left hi] at t
  intro t
  funext n i
  exact ite_eq_right_iff.mpr (t n i)

def Supported (I:Set G.Node) (v:(Evaluation.complex D h).E) := ∀i,i∉I → v i=0
theorem zero {I:Set G.Node} {v:(Evaluation.complex D h).E} (a:Supported h I v)
    {x:D.Total} (e:Avoid I x) (k:ℕ) : Evaluation.value h k v x=0 := by
  rw [Evaluation.evaluate]
  refine Finset.sum_eq_zero fun n _ => Finset.sum_eq_zero fun i _ => ?_
  by_cases t:i∈I
  · rw [e n i t,map_zero]
  change (Cochains.all (D.X i)).eval (v i) n _=0
  rw [a i t,Cochains.Kind.zero_eval,LinearMap.zero_apply]

theorem supported (I:Set G.Node) (f:D.Total →ₗ[ℂ] ℂ) :
    Supported h I (Evaluation.encode h (f.comp (keep D I))) := by
  intro i hi
  funext n σ
  change f (keep D I (Evaluation.place D n i (atom σ.val)))=0
  have e : Avoid I (Evaluation.place D n i (atom σ.val)) :=
    fun _ _ a => Evaluation.elsewhere D _ (.inr (fun j => hi (j.symm ▸ a)))
  rw [(avoids I _).mpr e,map_zero]

theorem cut {I:Set G.Node} {v:(Evaluation.complex D h).E} (a:Supported h I v) (k) :
    Supported h I ((Evaluation.P D h).part k v) :=
  fun i e => (congrArg (Series.cut (G.level i) k) (a i e)).trans (map_zero _)

end SharpPeriods.DeligneOrthogonal


end

/-! ## The dual description of the filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthogonal
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneShift DeligneGridMap DeligneNatural Cycles.Chains
variable {G:Diagram.Shape} {D:Diagram.System G} (h:D.Cancel)

open Deligne DeligneComplex DeligneDiagram
variable (I:Set G.Node) (k:ℕ) (f:Evaluation.Dual D k)
def Kills := ∀z:D.cycles k,Avoid I z.val → f (D.classOf k z)=0

theorem cocycle (g:Kills I k f) : ∃v:(Evaluation.complex D h).Z,
    Supported h I v.val ∧ Evaluation.pair h k ((Evaluation.P D h).at' k ((Evaluation.complex D h).cls v))=f := by
  let a := (keep D I).comp (D.cycles k).subtype
  let b := f.comp (D.classOf k)
  have t : a.ker≤b.ker := fun z hz => g z ((avoids I z.val).mp hz)
  obtain ⟨s,hs⟩ := Evaluation.factor (V:=↥(D.cycles k)) (W:=D.Total) a b t
  let m := s.comp (keep D I)
  have e (z:D.cycles k) : m z.val=f (D.classOf k z) := hs z
  let x := Evaluation.encode h m
  have r : (Evaluation.complex D h).d ((Evaluation.P D h).part k x)=0 := by
    rw [Grade.succ]
    apply Evaluation.detect
    intro u hu
    let z:D.cycles k := ⟨D.diff u,D.complex h k ⟨u,hu,rfl⟩⟩
    rw [Evaluation.boundary h _ k hu,Evaluation.reads h _ _ (D.diff_grade hu)]
    exact (e z).trans ((congrArg f ((D.class_zero k).mpr ⟨u,hu,rfl⟩)).trans (map_zero f))
  let v : (Evaluation.complex D h).Z := ⟨_,r⟩
  refine ⟨v,cut h (supported h I s) k,?_⟩
  change Evaluation.pairing h k ((Evaluation.P D h).mark k ((Evaluation.complex D h).cls v))=f
  rw [Evaluation.mark]
  apply LinearMap.ext;intro u;obtain ⟨z,rfl⟩ := Evaluation.onto D k u
  exact (Evaluation.marked h x k z.prop.1).trans ((Evaluation.reads h k m z.prop.1).trans (e z))

theorem dual (A:Face (Evaluation.P D h))
    (e:∀x,x∈A.v ↔ Supported h I x) (v:(Evaluation.P D h).H k) :
    v∈A.on k ↔ Kills I k (Evaluation.pair h k v) := by
  constructor
  · intro t z hz
    obtain ⟨x,_,d,r⟩ := (A.member k v).mp t
    change Evaluation.pairing h k v.val _=0
    rw [←r,Evaluation.formula]
    exact zero h ((e _).mp d) hz k
  intro t
  obtain ⟨x,d,r⟩ := cocycle h I k _ t
  rw [←Evaluation.injective h k r]
  let P := Evaluation.P D h
  exact (A.member k _).mpr ⟨P.z k x,P.idem k x.val,(e _).mpr (cut h d k),(P.cls k x).symm⟩

end SharpPeriods.DeligneOrthogonal


end

/-! ## Computing a weight as the annihilator of cycles in lower simplicial levels -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneOrthogonal
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneShift DeligneGridMap DeligneNatural Cycles.Chains
variable {G:Diagram.Shape} {D:Diagram.System G} (h:D.Cancel)

open Deligne DeligneComplex DeligneDiagram
variable {X:TopCat.{0}} {M:Set X} {k:ℕ} {q:∀i,C(D.X i,X)} (z:Hyperdescent.Pair.Resolves D M q k)
abbrev high (G:Diagram.Shape) (k:ℕ) (n:ℤ) : Set G.Node := {i | (k:ℤ)-G.level i ≤ n}
def Annihilates (n:ℤ) (x:DeligneRational.dual M k) :=
  ∀a:D.cycles k,Avoid (high G k n) a.val → x (z.linear (D.classOf k a))=0

abbrev weight (n:ℤ) :=
  ((DeligneColumns.columns ((full D).split h)).total.onWeight k (step k n G)).map
    (DeligneRational.comparison h z).toLinearMap

theorem formula (n:ℤ) (x:DeligneRational.dual M k) : x∈weight h z n ↔ Annihilates z n x := by
  let p := DeligneRational.comparison h z
  obtain ⟨v,rfl⟩ := p.surjective x
  let A := (DeligneColumns.columns ((full D).split h)).total.W (step k n G)
  have r (w) : w∈A.v ↔ Supported h (high G k n) w := by
    rw [DeligneShift.support]
    simp only [Supported,high,mem_ofPred,not_le]
  have e : p v∈weight h z n ↔ v∈A.on k := by
    constructor
    · rintro ⟨w,hw,t⟩;exact p.injective t ▸ hw
    exact fun d => ⟨v,d,rfl⟩
  rw [e,dual h _ k A r]
  have t (a) : p v (z.linear a)=Evaluation.pair h k v a := by
    change Evaluation.pair h k v (z.linear.symm (z.linear a))=_
    rw [LinearEquiv.symm_apply_apply]
  simp only [Kills,Annihilates,t]

theorem above {n:ℤ} (g:(k:ℤ)≤n) : weight h z n=⊤ := by
  refine top_unique fun x _ => (formula h z n x).mpr fun t ht => ?_
  have e : t=0 := Subtype.ext (funext fun j => funext fun i => ht j i (by change (k:ℤ)-G.level i≤n;omega))
  rw [e,map_zero,map_zero,map_zero]

theorem below {n:ℤ} (g:∀i:G.Node,k≥G.level i → n<(k:ℤ)-G.level i) : weight h z n=⊥ := by
  refine bot_unique fun x hx => ?_
  apply LinearMap.ext
  intro y
  obtain ⟨v,rfl⟩ := z.linear.surjective y
  obtain ⟨w,rfl⟩ := Evaluation.onto D k v
  refine (formula h z n x).mp hx w fun j i hi => w.prop.1 j i fun e => ?_
  exact not_lt_of_ge hi (g i (by omega))

theorem negative {n:ℤ} (g:n<0) : weight h z n=⊥ := below h z (fun _ _ => by omega)

variable [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]
    (S:DeligneNatural.Resolution M k)
theorem canonical (n:ℤ) (x:DeligneRational.dual M k) :
    x∈S.mixed.W n ↔ Annihilates S.resolves n x := by
  obtain ⟨_,⟨C⟩⟩ := S.has
  let A := DeligneTerms.regions C
  rw [S.computes A (DeligneTerms.reference A),DeligneTerms.weight]
  exact formula S.h.system S.resolves n x

structure Claims : Prop where
  orthogonal : ∀{G:Diagram.Shape} {D:Diagram.System G} (h:D.Cancel) {X:TopCat.{0}} {M:Set X}
    {k:ℕ} {q:∀i,C(D.X i,X)} (z:Hyperdescent.Pair.Resolves D M q k) (n:ℤ) (x:DeligneRational.dual M k),
    x∈weight h z n ↔ Annihilates z n x
  canonical : ∀{X:TopCat.{0}} {M:Set X} {k:ℕ} [Module.Finite ℤ (RelativeBetti.HZ (Cycles.Transport.pair M) k)]
    (S:DeligneNatural.Resolution M k) (n:ℤ) (x:DeligneRational.dual M k),
    x∈S.mixed.W n ↔ Annihilates S.resolves n x

theorem verified : Claims := ⟨@formula,@canonical⟩

end SharpPeriods.DeligneOrthogonal
