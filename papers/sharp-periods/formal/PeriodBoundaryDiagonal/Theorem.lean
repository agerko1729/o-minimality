module

public import PeriodBoundaryDiagonal.Monodromy

@[expose] public section

/-!
# Integral monodromy and the actual limiting mixed Tate structure
-/

namespace SharpPeriods.BoundaryDiagonal

open Set Function Filter Topology AlgebraicGeometry AlgebraicBundle GeometricPeriods DeligneGeometry

set_option autoImplicit false

noncomputable section

/-!
## Opposition for a filtration allowing repeated odd steps
-/

section d86opp

open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open KashiwaraRank (central centralW varies variesW)


open KashiwaraTate (Simple SimpleLimit Vanishes)

variable {E:Type}[AddCommGroup E][Module ℂ E] (A:ℤ→Submodule ℂ E)
    (W:Fin (l+1)→Submodule ℂ E)(n:Fin l→ℤ)(v:Monotone W)(w:StrictMono n)

include v w in
theorem opposed {K:Set E}(t:Hodge.Full K)(d:Antitone A)(z:∀i,RationalHodge.Rational K (W i))
    (e:∀i,n i%2≠0→W i.succ=W i.castSucc)(q:∀i,Simple A (W i.castSucc) (W i.succ) (n i)):
    KashiwaraLimit.Graded ((Deligne.Conjugation.lattice t).flags A d) W (AdmissibleGraded.level W n):=by
  intro i
  have a:=KashiwaraTate.centered W n v w i
  by_cases h:n i%2=0
  · exact KashiwaraTate.point_opposed _ _ _ _ _ a (KashiwaraTate.conjugate A _ _ _ t d (z _) (z _) (q i)) h
  intro j
  apply DeligneGeometry.empty
  rw [a,a,e i h,ite_self,ite_self]

end d86opp

/-!
## The mixed limit criterion with intrinsic Hodge–Tate filtrations
-/

section d86lim

open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open KashiwaraRank (central centralW varies variesW)


open KashiwaraTate (Simple SimpleLimit Vanishes)
variable (t:Good T)
include h t
theorem nearby : ∀ᶠ x in 𝓝[≠] (0:ℂ),∀ i : Fin l,Vanishes (varies T D C G Y Q x)
    (variesW T D C G Y Q x i.castSucc) (variesW T D C G Y Q x i.succ) (k i.val) := by
  filter_upwards [BoundaryDisc.near (c:=c/e)] with z hz i
  let x := G.point (z^e)
  let d := BoundaryMixed.read D.image C x
  let v := BoundaryLattice.right _ (BoundaryDisc.invertible (BoundaryDisc.ramify Y he) Q.B hz)
  exact (KashiwaraTate.map _ _ _ _ v).mpr ((KashiwaraTate.map _ _ _ _ d).mpr (ordinary T h _ (t _) i))

theorem at_zero (r : BoundaryMixed.NoJump T D C G.toGerm Q) (i : Fin l) :
    Vanishes (central T D C G Y Q) (centralW T D C G Y Q i.castSucc) (centralW T D C G Y Q i.succ) (k i.val) := by
  intro p hp
  obtain ⟨s,v,a,b⟩ := ((nearby T D h C G Y Q t).and ((r i.succ p).and (r i.castSucc p))).exists
  have t := v i p hp
  change (↑(Module.finrank ℂ _) : ℤ) - (↑(Module.finrank ℂ _) : ℤ)=0 at t
  dsimp only [varies,variesW] at t
  rw [a,b] at t
  exact t


theorem simple_limit (v : 0<z.im) (r : BoundaryMixed.NoJump T D C G.toGerm Q) : SimpleLimit T D C G Y Q z := by
  let x := point D C G Y z
  have := MixedFlags.finite P x
  intro i
  apply KashiwaraTate.simple _ _ _ _ (h.rising i x)
  · have a := (KashiwaraTate.map _ _ _ _ (H D C G Y z)).mpr (at_zero T D h C G Y Q t r i)
    rw [KashiwaraRank.weight T D h C G Y Q v,KashiwaraRank.weight T D h C G Y Q v] at a
    exact a
  have a := (KashiwaraRank.transport _ _ _ (H D C G Y z) _).mpr (KashiwaraRank.symmetry T D h C G Y Q r i)
  rw [KashiwaraRank.weight T D h C G Y Q v,KashiwaraRank.weight T D h C G Y Q v] at a
  exact a

theorem gradedLimit (r : SimpleLimit T D C G Y Q z) : Graded T D h C G Y Q a ha := by
  have w := BoundaryMixed.admissibleWeights T h
  have j := monodromy T h t (KashiwaraDisc.conclusion D C G Y a ha)
  unfold Graded KashiwaraBetti.Graded
  rw [j.2.2]
  exact opposed _ _ _ (w.increases _) (KashiwaraTate.indices T) _ _
    (fun i => (RationalHodge.rational_iff _ _).mpr (w.defined _ i)) (even T h _ (t _)) r

theorem numerical : (∃! Z,Limit T D C G Y Q a ha Z) ↔ BoundaryMixed.NoJump T D C G.toGerm Q := by
  rw [(KashiwaraDisc.limit_result T D h C G Y Q a ha).1]
  have j := monodromy T h t (KashiwaraDisc.conclusion D C G Y a ha)
  exact ⟨fun v => KashiwaraRank.no_jump T D h C G Y Q (KashiwaraRank.balanced T D h C G Y Q a ha v.1 v.2),
    fun r => ⟨j.1,gradedLimit T D h C G Y Q a ha t (simple_limit T D h C G Y Q t (a.source ▸ ha 0) r)⟩⟩

end d86lim

/-!
## Intrinsic characterization of the Tate types of a mixed Hodge structure
-/

section d86geo

open scoped Schemes Classical Topology
open MixedFlags (System Accepted)
open BoundaryIndex (Wt centers)
open BoundaryMixed (weights Both)
open AdmissibleGraded (level Drops Trivial)
open AdmissibleTate (Diagonal)
open KashiwaraTate (data Vanishes)
open KashiwaraNumbers (dim jump Balanced)
variable {S:Schemes.Space}[Smooth S.hom]{P:Pair S}{l:ℕ}{k:ℕ→ℤ}{d:ℤ}
    (T:System P l k){D:PerversePeriods.Realization P d}(h:Accepted T D)

variable {V:Type}[AddCommGroup V][Module ℂ V]{L:Set V}
    (M:Mixed L)(s:Shape M.W M.F)
include s
theorem spans (n p:ℤ)(b:2*p≤n):M.W n≤(M.F p⊓M.W n)⊔M.W (n-1):=by
  let f:=RationalHodge.conjugate M.full
  have v:(M.F (n+1-p)).comap f⊓M.W n≤M.W (n-1):=by
    intro x hx
    have t:f x∈M.W (n-1):=s.tail (n+1-p) n (by omega)
      ⟨hx.1,DeligneTate.stable M.full (M.rational _) hx.2⟩
    exact RationalHodge.involution M.full x ▸ DeligneTate.stable M.full (M.rational _) t
  exact ((M.opposed n).spans false p).trans (sup_le (sup_le le_sup_left (v.trans le_sup_right)) le_sup_right)

theorem graded_of:DeligneTate.graded M:=by
  refine ⟨fun q=>by simpa only [add_sub_cancel_right] using s.even (2*q+1) (by omega),fun q p=>?_⟩
  split_ifs with e
  · apply top_unique
    intro x _
    obtain ⟨y,rfl⟩:=(RationalHodge.low (M.prev (2*q)) (M.W (2*q))).mkQ_surjective x
    obtain ⟨u,hu,v,hv,g⟩:=Submodule.mem_sup.mp (spans M s (2*q) p (by omega) y.prop)
    let z:M.W (2*q):=⟨u,hu.2⟩
    refine ⟨z,hu.1,?_⟩
    change M.pr (2*q) z=M.pr (2*q) y
    rw [←sub_eq_zero,←map_sub,DeligneTate.pr_zero]
    change u-y.val∈M.W (2*q-1)
    rw [←g,show u-(u+v)= -v by abel]
    exact (M.W _).neg_mem hv
  apply le_bot_iff.mp
  rintro _ ⟨x,hx,rfl⟩
  exact (DeligneTate.pr_zero M _ x).mpr (s.tail p _ (by omega) ⟨hx,x.prop⟩)

omit s
theorem shape_iff:Shape M.W M.F ↔ DeligneTate.graded M:=⟨graded_of M,graded M⟩

end d86geo

/-!
## Admissibility and the unique mixed Hodge limit without a parity assumption on the indexing
-/

section d86end

open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open KashiwaraRank (central centralW varies variesW)


open KashiwaraTate (Simple SimpleLimit Vanishes)
open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b:ℝ} (g:C(punctured b,Schemes.Point S))(hg:Near g C.U G.toGerm)

open KashiwaraTate (Result)
theorem result (t : Good T) (hg : Near g C.U G.toGerm) : Result T D h C G Y Q a ha g := by
  have m := monodromy T h t (KashiwaraDisc.conclusion D C G Y a ha)
  have v := (BoundaryTransport.all D C G Y T h Q g hg).1.trans (KashiwaraDisc.relative T D h C G Y Q a ha)
  have b : BoundaryMixed.Passes T D g ↔ BoundaryMixed.NoJump T D C G.toGerm Q := by
    rw [BoundaryMixed.Passes,and_iff_left (v.mpr m.1),BoundaryInvariance.local_test T h h C _ g hg,
      BoundaryMixed.unipotent _ _ _ _ h Q,BoundaryMixed.rank_iff _ _ _ _ _ h]
  have u := b.trans (numerical T D h C G Y Q a ha t).symm
  have r := KashiwaraDisc.limit_result T D h C G Y Q a ha
  exact ⟨v.mpr m.1,u,⟨fun c => simple_limit T D h C G Y Q t (a.source ▸ ha 0) (b.mp c),
    fun c => u.mpr (r.1.mpr ⟨m.1,gradedLimit T D h C G Y Q a ha t c⟩)⟩,fun Z v => ((r.2 Z v).1).trans m.2.2,r⟩


end d86end

/-!
## Identification of the limit as a mixed Tate structure
-/

section d86mixed

open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open KashiwaraRank (central centralW varies variesW)


open KashiwaraTate (Simple SimpleLimit Vanishes)
open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b:ℝ} (g:C(punctured b,Schemes.Point S))(hg:Near g C.U G.toGerm)

variable {V:Type}[AddCommGroup V][Module ℂ V] (A:ℤ→Submodule ℂ V)
    (W:Fin (l+1)→Submodule ℂ V)(n:Fin l→ℤ)
theorem intrinsic (v:BoundaryIndex.Indexed W n)
    (u:∀i,n i%2≠0→W i.succ=W i.castSucc)(r:∀i,Simple A (W i.castSucc) (W i.succ) (n i)):
    Shape (AdmissibleGraded.level W n) A:=by
  obtain ⟨q,t,w⟩:=v
  constructor
  · intro j a'
    by_cases e':∃i,n i=j
    · obtain ⟨i,rfl⟩:=e'
      rw [BoundaryIndex.next t w,BoundaryIndex.prev t w q]
      exact u i a'
    exact BoundaryIndex.unchanged _ (fun i h'=>e' ⟨i,h'⟩)
  intro p j a'
  by_cases e':∃i,n i=j
  · obtain ⟨i,rfl⟩:=e'
    rw [BoundaryIndex.next t w,BoundaryIndex.prev t w q,inf_comm]
    have y:=r i p
    rw [ite_eq_left a'] at y
    exact le_sup_right.trans y.le
  rw [BoundaryIndex.unchanged j (fun i h'=>e' ⟨i,h'⟩)]
  exact inf_le_right

private theorem determined {L:Set V}{A B:Mixed L}(u:A.W=B.W)(v:A.F=B.F):A=B:=by
  obtain ⟨_,_,_,_,_,_,_,_,_⟩:=A
  obtain ⟨_,_,_,_,_,_,_,_,_⟩:=B
  cases u;cases v;rfl

variable (v:Good T)
local notation "s" => point D C G Y z
include h v hg in
theorem mixed (Z:Mixed (P.lattice.carrier s))(m:Limit T D C G Y Q a ha Z):
    DeligneTate.graded Z:=by
  let r:=result T D h C G Y Q a ha g v hg
  have q':=r.filtration.mp (r.criterion.mpr ⟨Z,m,fun Z' h'=>?_⟩)
  · apply graded_of
    rw [m.1,r.weight Z m]
    exact intrinsic _ _ _ (BoundaryIndex.indexed h s) (even T h s (v s)) q'
  exact determined ((r.weight Z' h').trans (r.weight Z m).symm) (h'.1.trans m.1.symm)

end d86mixed

/-!
## Integral monodromy and the actual limiting mixed Tate structure
-/

section d86cert

open BoundaryTransport (Tube H loop)
open BoundaryMixed (weights limit Solution)
open RelativeBetti.Monodromy (upper)
open scoped Schemes Classical Topology

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a)
open KashiwaraNumbers (dim jump Balanced)
open KashiwaraDisc (F point centers Limit Graded)
open scoped CurveTest CurveTest.DiscGerm
open KashiwaraRank (central centralW varies variesW)


open KashiwaraTate (Simple SimpleLimit Vanishes)
open RelativeBetti.DiscMonodromy (Near)
open RelativeBetti.Monodromy (punctured)
variable {b:ℝ} (g:C(punctured b,Schemes.Point S))(hg:Near g C.U G.toGerm)

open KashiwaraTate (Result)
def Claims : Prop := ∀ {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ} {c : ℝ}
  (T : MixedFlags.System P l k) (D : PerversePeriods.Realization P d) (h : MixedFlags.Accepted T D)
  (C : Chart D.image.M) (G : Tube C.ring c) (Y : Solution D C G.toGerm c)
  {e : ℕ} {he : 0<e} (Q : BoundaryLattice.Chart (BoundaryDisc.ramify Y he) {0})
  {z : ℂ} (a : Path z (z+1)) (ha : upper a) {b : ℝ} (g : C(punctured b,Schemes.Point S)),
  Good T → Near g C.U G.toGerm → Result T D h C G Y Q a ha g ∧
    ∀ Z,Limit T D C G Y Q a ha Z → DeligneTate.graded Z

theorem verified : Claims :=by
  intro S _ P l k d c T D h C G Y e he Q z a ha b g t v
  exact ⟨result T D h C G Y Q a ha g t v,mixed T D h C G Y Q a ha g v t⟩

end d86cert

end
end SharpPeriods.BoundaryDiagonal
