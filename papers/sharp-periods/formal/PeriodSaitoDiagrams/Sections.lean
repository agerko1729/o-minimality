module

public import PeriodSaitoDiagrams.Images

@[expose] public section

/-!
# Locally lifting every section to a sum of sections from a family of sources
-/

noncomputable section

namespace SharpPeriods.SaitoDiagrams

open Set Function Filter CategoryTheory AlgebraicGeometry GeometricPeriods
open Schemes (Space Point)
open DeligneStrata (Structure W F)
open DeligneSystems (slot index weights flags depth Span Layers At lo hi Flat Identifies Realized Admissible travel space lattice)
open DeligneDescentFlags (joint)
open DeligneMorphism (Parallel)
open RationalHodge (Agrees)
open DeligneEffective (Effective)
open MixedComparison (V)
open scoped Classical Topology Schemes
set_option autoImplicit false
variable {S : Space} [Smooth S.hom] {P : Pair S} {M : Structure P} {d l : ℕ} {x y : Point S}
open MixedProducts (Generates Separates)
open BoundaryProjection (Map)
open SaitoPolarizations (Ordinary Column Ready All Preserved)
open DeligneDescentFlags (Maps)
open scoped BigOperators
variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Pair S} {R : κ → Pair S}
  {N : ∀i,Structure (Q i)} {H : ∀j,Structure (R j)}
  (f : ∀i,Map (Q i) P) (g : ∀j,Map P (R j))


open AlgebraicBundle (Op)
open HodgeWeights (Flag)
open MixedFlags (Generated read sections)
open scoped AlgebraicGeometry
namespace Generators
variable {s : ℤ} (D : PerversePeriods.Realization P s) (A B : ∀i,Flag (Q i)) (X Y : Flag P)

abbrev model (Q : Pair S) := PerversePeriods.canonical Q 0
abbrev map (i : ι) := ((f i).algebraic (model (Q i)) D).choose
abbrev part (U : S.left.Opens) (i : ι) := DeligneMorphism.sub (model (Q i)).image D.image (map f D i) (A i) U
abbrev all (U : S.left.Opens) := ⨆i,part f D A U i
def Covers := ∀x,X x=(MixedProducts.layers (fun i => A i x)).map (MixedProducts.combine (left f x))
variable (h : Covers f A X)

include h in
theorem into (i : ι) : (f i).sub (A i)≤X := by
  intro x
  rw [h x,MixedProducts.generates]
  exact le_iSup (fun i => (A i x).map ((f i).field x)) i

include h in
theorem inside (U : S.left.Opens) : all f D A U≤sections D.image X U := iSup_le fun i =>
  (DeligneMorphism.inside (f i) _ _ _ ((f i).algebraic _ _).choose_spec.1.1 _ _).trans
    (MixedFlags.shift _ _ _ (into f A X h i))

omit [Fintype ι] in
theorem cut {U T : S.left.Opens} (e : T≤U) {c : Γ(D.image.M,U)} (t : c∈all f D A U) :
    AlgebraicBundle.Stalk.cut D.image.M e c∈all f D A T := by
  refine Submodule.iSup_induction _ (motive:=fun x => AlgebraicBundle.Stalk.cut D.image.M e x∈all f D A T) t ?_ ?_ ?_
  · exact fun i _ s => Submodule.mem_iSup_of_mem i (DeligneMorphism.restrict _ _ _ _ e s)
  · simp
  intro x y s u
  rw [map_add];exact Submodule.add_mem _ s u

include h in
theorem lifts (r : ∀i,HodgeFlags.Step (model (Q i)).image (A i)) (u : HodgeFlags.Step D.image X)
    (U : Op S) (x : Point S) (hx : Schemes.origin x∈U.val) :
    ∃(C : Op S) (_ : C≤U),Schemes.origin x∈C.val ∧ sections D.image X C.val=all f D A C.val := by
  obtain ⟨J,hy,j,he⟩ := MixedFlags.constant_chart D.image _ (MixedFlags.locally_constant _ _ u) hx
  have t : ∀v∈X x,∃c∈all f D A J.U.val,read D.image x hy c=v := by
    intro v b
    rw [h x] at b
    obtain ⟨w,k,rfl⟩ := b
    have e (i) : ∃c∈all f D A J.U.val, read D.image x hy c=(f i).field x (w i) := by
      obtain ⟨y,l,m⟩ := MixedFlags.generated _ _ (r i) x J.U hy _ (k i)
      exact ⟨_,Submodule.mem_iSup_of_mem i ⟨y,l,rfl⟩,(((f i).algebraic _ _).choose_spec.1.1 _ x hy y).trans
        (congrArg ((f i).field x) m)⟩
    choose z a b using e
    exact ⟨∑i,z i,Submodule.sum_mem _ (fun i _ => a i),(map_sum _ _ _).trans (Finset.sum_congr rfl (fun i _ => b i))⟩
  obtain ⟨B,ha,hb,hc⟩ := MixedFlags.choose D.image _ J hy _ (inside f D A X h _) t
  have full : B.Full := fun y l => ((he y (B.k l)).trans ha.symm).le
  refine ⟨B.O,le_trans B.k j,hb,le_antisymm ?_ (inside f D A X h _)⟩
  intro v a
  obtain ⟨q,rfl⟩ := B.expansion full v a
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (cut f D A B.k (hc i))
end Generators


end SharpPeriods.SaitoDiagrams
