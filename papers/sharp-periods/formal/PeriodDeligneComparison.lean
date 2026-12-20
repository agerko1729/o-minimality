module

public import PeriodDeligneUnpack

@[expose] public section

/-! # An explicit cocycle representing the inverse relative comparison map -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComparison
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneGridMap DeligneGrid DeligneUnpack DeligneMarkedFaces DeligneRational Cycles.Chains
open scoped AffineRings
variable {X:TopCat.{0}} {M:Set X} {k:ℕ}

open RelativeBetti
variable {G:Diagram.Shape} {D:Diagram.System G} (h:D.Cancel) {q:∀i,C(D.X i,X)}
    (a:Hyperdescent.Pair.Resolves D M q k) (v:Kronecker.Cocycles (S M k))

def lift : (Evaluation.complex D h).Z where
  val := (Evaluation.P D h).part k (pulled h M q k v)
  property := by
    change (Evaluation.complex D h).d ((Evaluation.P D h).part k _)=0
    rw [Grade.succ]
    apply Evaluation.detect
    intro u hu
    let z:D.cycles k := ⟨D.diff u,D.complex h k ⟨u,hu,rfl⟩⟩
    rw [Evaluation.boundary h _ k hu,pulled,Evaluation.reads h _ _ (D.diff_grade hu)]
    exact (evaluation M k v (a.represents z)).symm.trans
      (by change functional M k v (a.linear (D.classOf k z))=0
          rw [(D.class_zero k).mpr ⟨u,hu,rfl⟩,map_zero,map_zero])

theorem inverse : representing h a (lift h a v)=functional M k v :=
  (DeligneRational.represents h a _ _).mpr (fun z => Evaluation.marked h _ k z.prop.1)

theorem bottom (i:G.Node) (e:G.level i=0) (σ:↥((Cochains.all (D.X i)).pick k)) :
    (lift h a v).val i k σ = v.val (rel M k (atom ((q i).comp σ.val))) := by
  change (if k+G.level i=k then (pulled h M q k v) i k else 0) σ=_
  rw [ite_eq_left (by omega)]
  change v.val (rel M k (Hyperdescent.Pair.project D q k (Evaluation.place D k i (atom σ.val))))=_
  rw [project_here,mapping_atom]

theorem off (i:G.Node) (n:ℕ) (e:G.level i≠0 ∨ n≠k) : (lift h a v).val i n=0 := by
  change (if n+G.level i=k then (pulled h M q k v) i n else 0)=_
  split
  · funext σ
    change v.val (rel M k (Hyperdescent.Pair.project D q k (Evaluation.place D n i (atom σ.val))))=0
    rw [project_other _ _ _ _ (by omega),map_zero]
    exact map_zero v.val
  rfl

end SharpPeriods.DeligneComparison


end

/-! ## Commutativity of relative Betti pullback on the two explicit complexes -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComparison
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneGridMap DeligneGrid DeligneUnpack DeligneMarkedFaces DeligneRational Cycles.Chains
open scoped AffineRings
variable {X:TopCat.{0}} {M:Set X} {k:ℕ}
open DeligneLine (G)
open RelativeBetti
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {S:Row K m} {T:Double K m}
    {D:Diagram.System G} (u:Unpack S T) (A:Model T D) (h:D.Cancel)
    {f:∀i,C(S.space.X i,X)} {g:∀i,C(D.X i,X)}
    (a:Hyperdescent.Pair.Resolves S.space M f k) (b:Hyperdescent.Pair.Resolves D M g k)

def Compatible (u:Unpack S T) (A:Model T D) (f:∀i,C(S.space.X i,X)) (g:∀i,C(D.X i,X)) :=
  ∀j:Cech.Index m,Plain j → Cech.level j=0 → (f j).comp (u.points 0 j)=(g 0).comp (A.q 0 j)
variable (t:Compatible u A f g) (v:Kronecker.Cocycles (DeligneRational.S M k))
include t in
theorem cochains :
    (u.cochains u.ordinary).z (lift S.square a v)=(A.lift h).total.z (lift h b v) := by
  apply Subtype.ext
  funext i j
  change Cech.Index m at j
  change (Cochains.global (u.points i j)).f ((lift S.square a v).val (atNode i j))=
    DeligneAugmentation.cochain (T.X i).square (A.q i) ((lift h b v).val i) j
  by_cases p:Plain j
  swap
  · exact @Subsingleton.elim _ ((u.singular u.ordinary).empty i j p) _ _
  have eq : (Cech.shape m).level (atNode i j)=Cech.level j+G.level i := grade i p
  by_cases l:Cech.level j=0
  swap
  · refine Eq.trans ?_ (DeligneAugmentation.above (T.X i).square (A.q i) _ j l).symm
    funext n σ
    change (lift S.square a v).val (atNode i j) n _=0
    rw [off S.square a v _ n (.inl (by omega))];rfl
  refine Eq.trans ?_ (DeligneAugmentation.bottom (T.X i).square (A.q i) _ j l).symm
  funext n σ
  change (lift S.square a v).val (atNode i j) n _=(lift h b v).val i n _
  by_cases e:G.level i=0 ∧ n=k
  swap
  · rw [off S.square a v _ n (by omega),off h b v _ n (by omega)];rfl
  have y:i=(0:G.Node) := Fin.ext ((DeligneLine.level i).symm.trans e.1)
  subst i
  have r := e.2
  subst n
  rw [bottom S.square a v _ (by omega),bottom h b v _ rfl]
  exact congrArg (fun q => v.val (rel M k (atom (q.comp σ.val)))) (t j p l)

end SharpPeriods.DeligneComparison


end

/-! ## Agreement with integration on the original relative Čech complex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComparison
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneGridMap DeligneGrid DeligneUnpack DeligneMarkedFaces DeligneRational Cycles.Chains
open scoped AffineRings
variable {X:TopCat.{0}} {M:Set X} {k:ℕ}
open DeligneLine (G)
open RelativeBetti
variable {K:Type} [CommRing K] [Algebra ℂ K] {m:ℕ} {S:Row K m} {T:Double K m}
    {D:Diagram.System G} (u:Unpack S T) (A:Model T D) (h:D.Cancel)
    {f:∀i,C(S.space.X i,X)} {g:∀i,C(D.X i,X)}
    (a:Hyperdescent.Pair.Resolves S.space M f k) (b:Hyperdescent.Pair.Resolves D M g k)

variable (t:Compatible u A f g)
include t in
theorem identifies (x:(Evaluation.P S.space S.square).H k) (y:(Evaluation.P D h).H k)
    (s:comparison S.square a x=comparison h b y) :
    (u.preserves u.ordinary).map k x=(third A h).map k y := by
  obtain ⟨v,hv⟩ := DeligneRational.onto M k (comparison h b y)
  have c := inverse S.square a v
  have d := inverse h b v
  unfold representing at c d
  rw [←(comparison S.square a).injective (c.trans (hv.trans s.symm)),
      ←(comparison h b).injective (d.trans hv)]
  rw [(u.preserves u.ordinary).comm,(third A h).comm,Map.cls,Map.cls,cochains u A h a b t]

variable (E:S.Presentation) (P:T.Presentation) (w:T.Smooth)
abbrev left := (comparison S.square a).toLinearMap.comp (S.graded E k)
abbrev right := (compare A h P w k).trans (comparison h b)

include t in
theorem agrees (x:S.abs.H k) : right A h b P w (u.grade.map k x)=left a E x := by
  let y := (comparison h b).symm (left a E x)
  have e := identifies u A h a b t (S.graded E k x) y ((comparison h b).apply_symm_apply _).symm
  have q : compare A h P w k (u.grade.map k x)=y :=
    (characterized A h P w k _ y).mpr ((u.through E P k x).trans (congrArg _ e))
  exact (congrArg (comparison h b) q).trans ((comparison h b).apply_symm_apply _)

include t in
theorem filtration (r:u.Complete) (p:ℤ) : (PureForms.F S.abs k p).map (left a E)=
    ((Unpack.F T).on k p).map (right A h b P w).toLinearMap := by
  rw [←u.filtered r,←Submodule.map_comp]
  exact congrArg (fun g => (PureForms.F S.abs k p).map g)
    (LinearMap.ext (fun x => (agrees u A h a b t E P w x).symm))

end SharpPeriods.DeligneComparison


end

/-! ## Commutation and equality on every filtered step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneComparison
open CategoryTheory AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram
open DeligneGridMap DeligneGrid DeligneUnpack DeligneMarkedFaces DeligneRational Cycles.Chains
open scoped AffineRings
variable {X:TopCat.{0}} {M:Set X} {k:ℕ}

open DeligneLine (G)
structure Claims : Prop where
  periods : ∀{X:TopCat.{0}}{M:Set X}{k:ℕ}{K:Type}[CommRing K][Algebra ℂ K]{m:ℕ}
    {S:Row K m}{T:Double K m}{D:Diagram.System G}(u:Unpack S T)(A:Model T D)(h:D.Cancel)
    {f:∀i,C(S.space.X i,X)} {g:∀i,C(D.X i,X)}
    (a:Hyperdescent.Pair.Resolves S.space M f k) (b:Hyperdescent.Pair.Resolves D M g k),
    Compatible u A f g → ∀(E:S.Presentation)(P:T.Presentation)(w:T.Smooth),
    (∀x:S.abs.H k,right A h b P w (u.grade.map k x)=left a E x) ∧
    (u.Complete → ∀p,(PureForms.F S.abs k p).map (left a E)=((Unpack.F T).on k p).map (right A h b P w).toLinearMap)
theorem verified : Claims := ⟨fun {_ _ _ _} _ _ {_ _ _ _} u A h {_ _} a b t E P w =>
  ⟨agrees u A h a b t E P w,filtration u A h a b t E P w⟩⟩

end SharpPeriods.DeligneComparison
