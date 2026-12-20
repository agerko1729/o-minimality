module

public import PeriodDelignePairs
public import PeriodDeligneOrthogonal

@[expose] public section

/-! # Cycles without marked components are exactly the absolute cycles -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePairWeights
open CategoryTheory AlgebraicGeometry Topology AlgebraicBundleDiagram Cycles.Chains
open DeligneOrthogonal DeligneLineBetti
open DeligneLine (G edge)
variable (D:Diagram.System G) (h:D.Cancel) (e:IsEmbedding (inc D))

abbrev M (D:Diagram.System G) : Set (D.X 0) := range (inc D)
def forget {X:TopCat.{0}} (V:Set X) : Cycles.Transport.pair (∅:Set X) ⟶ Cycles.Transport.pair V :=
  DeligneExcision.move (ContinuousMap.id _) (empty_subset _)
abbrev pull {X:TopCat.{0}} (V:Set X) (k:ℕ) := RelativeBetti.pull k (forget V)

theorem same {X:TopCat.{0}} (V:Set X) {k:ℕ} {x:Chain X k} {a:H (∅:Set X) k} (t:Represents ∅ k x a) :
    Represents V k x ((Cycles.Transport.singular k).map (forget V) a) := by
  have b := t.map (forget V)
  change Represents V k (mapping (ContinuousMap.id _) k x) _ at b
  rwa [mapping_id] at b

theorem represents {k:ℕ} (s:D.cycles k) :
    Represents (M D) k (s.val k 0) ((resolves D e h k).linear (D.classOf k s)) := by
  rw [←D.identify_project,Hyperdescent.Pair.Resolves.linear_apply,←DeligneLineBetti.project D s.prop.1]
  exact (resolves D e h k).represents s

theorem bottom {k:ℕ} (s:D.cycles k) (t:Avoid (high G k ((k:ℤ)-1)) s.val) :
    IsCycle ∅ k (s.val k 0) := by
  cases k with
  | zero => trivial
  | succ k =>
    apply (Cochains.cycle_iff _).mpr
    have b : D.diff s.val k 0=0 := congrFun (congrFun s.prop.2 k) 0
    have r : s.val k 1=0 := t k 1 (show ((k+1:ℕ):ℤ)-1≤_ from le_rfl)
    rw [step,r,map_zero,add_zero] at b
    exact b

include h e in
theorem extend {k:ℕ} {v:Chain (D.X 0) k} (a:IsCycle ∅ k v) :
    ∃s:D.cycles k,s.val k 0=v ∧ Avoid (high G k ((k:ℤ)-1)) s.val := by
  have t : put D 0 k v∈D.cycles k := by
    cases k with
    | zero =>
      have b : put D 0 0 v∈D.grade 0 := put_grade D 0 0 v
      exact ⟨b,D.degree_zero b⟩
    | succ k =>
      have b : boundary _ k v=0 := (Cochains.cycle_iff _).mp a
      have q := pack_cycle D e h k v 0 (by rw [b,map_zero,add_zero])
      have : put D 1 k 0=0 := by funext n i;simp [put,Hyperdescent.here]
      rwa [pack,this,add_zero] at q
  refine ⟨⟨_,t⟩,gets D 0 k v,fun n i b => drops D 0 k v n i ?_⟩
  intro r
  subst i
  change (k:ℤ)-0≤k-1 at b
  omega

end SharpPeriods.DelignePairWeights


end

/-! ## The weight k−1 step is the kernel of forgetting the marking -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePairWeights
open CategoryTheory AlgebraicGeometry Topology AlgebraicBundleDiagram Cycles.Chains
open DeligneOrthogonal DeligneLineBetti
open DeligneLine (G edge)
variable (D:Diagram.System G) (h:D.Cancel) (e:IsEmbedding (inc D))

theorem kernel (k:ℕ) : weight h (resolves D e h k) ((k:ℤ)-1)=(pull (M D) k).ker := by
  ext x
  rw [formula]
  constructor
  · intro hx
    apply LinearMap.ext
    intro a
    obtain ⟨v,hv⟩ := representative _ _ a
    obtain ⟨s,hs,b⟩ := extend D h e hv.isCycle
    have t := represents D h e s
    rw [hs] at t
    have z := Cycles.Chains.image_injective _ _ (t.symm.trans (same (M D) hv))
    change x ((Cycles.Transport.singular k).map (forget (M D)) a)=0
    rw [←z]
    exact hx s b
  intro hx s b
  obtain ⟨a,ha⟩ := (bottom D s b).represents
  rw [Cycles.Chains.image_injective _ _ ((represents D h e s).symm.trans (same (M D) ha))]
  exact LinearMap.congr_fun hx a

def W {X:TopCat.{0}} (V:Set X) (k:ℕ) (n:ℤ) : Submodule ℂ (DeligneRational.dual V k) :=
  if (k:ℤ)≤n then ⊤ else if n=(k:ℤ)-1 then (pull V k).ker else ⊥

theorem weights (k:ℕ) (n:ℤ) : weight h (resolves D e h k) n=W (M D) k n := by
  unfold W
  split
  · exact above _ _ ‹_›
  split
  · subst n;exact kernel D h e k
  apply below
  intro i _
  have t : i.val<2 := i.isLt
  rw [DeligneLine.level]
  omega

open scoped Schemes
variable {X Y:Schemes.Space} (i:Y⟶X) [DeligneTerms.Pure X] [DeligneTerms.Pure Y] [IsClosedImmersion i.left]

theorem computes (k:ℕ) : (DelignePairs.mixed i k).W=W (DelignePairs.mark i) k := by
  have := DelignePairs.finite i k
  have := DelignePairs.pure i
  obtain ⟨m,⟨L⟩⟩ := DelignePairs.covers i
  let A := DeligneTerms.regions L
  funext n
  rw [DelignePairs.computes i k A (DeligneTerms.reference A),DeligneTerms.weight]
  exact weights (DelignePairs.space i) (DelignePairs.cancel i).system (Schemes.closed_embedding i).isEmbedding k n

structure Claims : Prop where
  kernel : ∀(D:Diagram.System G) (h:D.Cancel) (e:IsEmbedding (inc D)) (k:ℕ),
    weight h (resolves D e h k) ((k:ℤ)-1)=(pull (M D) k).ker
  pair : ∀{X Y:Schemes.Space}(i:Y⟶X) [DeligneTerms.Pure X] [DeligneTerms.Pure Y] [IsClosedImmersion i.left]
    (k:ℕ), (DelignePairs.mixed i k).W=W (DelignePairs.mark i) k
theorem verified : Claims := ⟨@kernel,@computes⟩

end SharpPeriods.DelignePairWeights
