module

public import PeriodDeligneGridMap

@[expose] public section

/-! # A forward map on total cycles when the underlying diagram shapes can differ -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePullback
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneSubdiagram DeligneGridMap Cycles.Chains
variable {G H:Diagram.Shape} {p:Faces H G} {D:Diagram.System G} {E:Diagram.System H}
  (u:Move p D E) (h:D.Cancel) (w:E.Cancel)

def push (k:ℕ) (x:E.Total) : D.Total :=
  ∑n∈Finset.range (k+1),∑i,Evaluation.place D n (p.node i) (mapping (u.g i) n (x n i))

variable {k:ℕ} {x:E.Total}

theorem grade (hx:x∈E.grade k) : push u k x∈D.grade k := by
  refine Submodule.sum_mem _ fun n _ => Submodule.sum_mem _ fun i _ => ?_
  by_cases b:n+H.level i=k
  · apply Evaluation.home;rw [p.level,b]
  rw [hx n i b,map_zero,map_zero]
  exact Submodule.zero_mem _

theorem entry (v:(Evaluation.complex D h).E) (n i z) :
    Evaluation.cochain w ((u.cochains h w).total.f v) n i z=
      Evaluation.cochain h v n (p.node i) (mapping (u.g i) n z) := by
  rw [←sum_atoms z]
  simp only [map_sum,map_smul,Evaluation.simple,mapping_atom];rfl

theorem value (v:(Evaluation.complex D h).E) (hx:x∈E.grade k) :
    Evaluation.value w k ((u.cochains h w).total.f v) x=Evaluation.value h k v (push u k x) := by
  rw [Evaluation.evaluate,push]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases b:n+H.level i=k
  · rw [Evaluation.position h v k (by rw [p.level,b]),entry]
  rw [hx n i b,map_zero,map_zero,map_zero,map_zero]

theorem separate {y:D.Total} (hy:y∈D.grade k)
    (v:∀a,Evaluation.value h k a y=0) : y=0 := by
  have e (f:D.Total→ₗ[ℂ]ℂ) : f y=0 := (Evaluation.reads h k f hy).symm.trans (v _)
  funext n i
  ext σ
  exact e {toFun z := z n i σ, map_add' _ _ := rfl,map_smul' _ _ := rfl}

include h w in
theorem cycle (hx:x∈E.cycles k) : push u k x∈D.cycles k := by
  have b := grade u hx.1
  refine ⟨b,?_⟩
  cases k with
  | zero => exact D.degree_zero b
  | succ k =>
    refine separate h (D.diff_grade b) fun a => ?_
    rw [←Evaluation.boundary h _ k b,←value u h w _ hx.1,←(u.cochains h w).total.chain]
    exact Evaluation.closed w (k+1) _ ⟨x,hx⟩

abbrev cycles (z:E.cycles k) : D.cycles k := ⟨push u k z.val,cycle u h w z.prop⟩

end SharpPeriods.DelignePullback


end

/-! ## Projection of a total cycle to the target pair -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePullback
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneSubdiagram DeligneGridMap Cycles.Chains
variable {G H:Diagram.Shape} {p:Faces H G} {D:Diagram.System G} {E:Diagram.System H}
  (u:Move p D E) (h:D.Cancel) (w:E.Cancel)

open Hyperdescent.Pair
variable {X Y:TopCat.{0}} (f:∀i,C(D.X i,X)) (g:∀i,C(E.X i,Y)) (k:ℕ)


def Compatible (c:C(Y,X)) := ∀i,H.level i=0 → (f (p.node i)).comp (u.g i)=c.comp (g i)

theorem commute {c:C(Y,X)} (e:Compatible u f g c) {x:E.Total} (hx:x∈E.grade k) :
    project D f k (push u k x)=mapping c k (project E g k x) := by
  unfold push
  simp only [map_sum]
  rw [Finset.sum_eq_single k]
  · change _=mapping c k (∑i,mapping (g i) k (x k i))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [DeligneRational.project_here]
    by_cases h:H.level i=0
    · rw [←mapping_comp,←mapping_comp,e i h]
    rw [hx k i (by omega),map_zero,map_zero,map_zero,map_zero]
  · intro n _ hn;exact Finset.sum_eq_zero fun _ _ => DeligneRational.project_other f k _ _ hn
  simp

variable {f g k} {M:Set X} {N:Set Y} (a:Resolves D M f k) (b:Resolves E N g k)
    (c:Cycles.Transport.pair N ⟶ Cycles.Transport.pair M)
    (e:Compatible u f g (underlying c))
include e in
theorem homology (z:E.cycles k) :
    a.linear (D.classOf k (cycles u h w z))=(Cycles.Transport.singular k).map c (b.linear (E.classOf k z)) := by
  rw [←D.identify_project,←E.identify_project,a.linear_apply,b.linear_apply]
  apply Cycles.Chains.image_injective
  have s := (b.represents z).map c
  have t := a.represents (cycles u h w z)
  exact t.symm.trans ((congrArg (residue M k) (commute u f g k e z.prop.1)).trans s)

end SharpPeriods.DelignePullback


end

/-! ## Naturality of relative comparison under the original maps on pairs -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DelignePullback
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneSubdiagram DeligneGridMap Cycles.Chains
variable {G H:Diagram.Shape} {p:Faces H G} {D:Diagram.System G} {E:Diagram.System H}
  (u:Move p D E) (h:D.Cancel) (w:E.Cancel)

open Hyperdescent.Pair
variable {X Y:TopCat.{0}} {f:∀i,C(D.X i,X)} {g:∀i,C(E.X i,Y)}
    {k:ℕ} {M:Set X} {N:Set Y} (a:Resolves D M f k) (b:Resolves E N g k)
    (c:Cycles.Transport.pair N ⟶ Cycles.Transport.pair M)
    (e:Compatible u f g (underlying c))

include e in
theorem betti (x:(Evaluation.P D h).H k) : DeligneRational.comparison w b (u.betti h w k x)=
    RelativeBetti.pull k c (DeligneRational.comparison h a x) := by
  obtain ⟨t,ht⟩ := (Evaluation.complex D h).onto x.val
  rw [←(Evaluation.P D h).fixes k x,←ht]
  change DeligneRational.comparison w b ((u.grade h w).map k _)=_
  rw [(u.grade h w).comm,Map.cls]
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := b.linear.surjective y
  obtain ⟨s,rfl⟩ := Evaluation.onto E k z
  change DeligneRational.representing w b _ _=DeligneRational.representing h a _
    ((Cycles.Transport.singular k).map c (b.linear (E.classOf k s)))
  rw [←homology u h w a b c e,DeligneRational.computation,DeligneRational.computation]
  exact value u h w t.val s.prop.1

structure Claims : Prop where
  natural : ∀{G H:Diagram.Shape} {p:Faces H G} {D:Diagram.System G} {E:Diagram.System H}
    (u:Move p D E) (h:D.Cancel) (w:E.Cancel) {X Y:TopCat.{0}} {f:∀i,C(D.X i,X)} {g:∀i,C(E.X i,Y)}
    {k:ℕ} {M:Set X} {N:Set Y} (a:Resolves D M f k) (b:Resolves E N g k)
    (c:Cycles.Transport.pair N ⟶ Cycles.Transport.pair M),Compatible u f g (underlying c) →
      (∀z:E.cycles k,a.linear (D.classOf k (cycles u h w z))=(Cycles.Transport.singular k).map c (b.linear (E.classOf k z))) ∧
      ∀x,DeligneRational.comparison w b (u.betti h w k x)=
        RelativeBetti.pull k c (DeligneRational.comparison h a x)
theorem verified : Claims := ⟨fun u h w _ _ _ _ _ _ _ a b c e => ⟨homology u h w a b c e,betti u h w a b c e⟩⟩

end SharpPeriods.DelignePullback
