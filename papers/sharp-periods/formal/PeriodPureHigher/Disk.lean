module

public import PeriodPureHigher.Union

@[expose] public section

/-! # Punctured disks and extension across marks in higher degree -/

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

variable {U T:Set X}(u:IsOpen U)(t:IsOpen T)

open Complex PureMeridian.Disk
variable (D:Disk X)(j:Bool)

def half:Chart X:=D.c.restrOpen {z|0<(D.rot j z).im} (isOpen_lt continuous_const (by unfold rot;fun_prop))

theorem region:(half D j).target=D.upper j:=by
  ext y
  constructor
  · intro h
    exact ⟨D.c.symm y,⟨D.c.map_target h.1,h.2⟩,D.c.right_inv h.1⟩
  rintro ⟨z,hz,rfl⟩
  refine ⟨D.c.map_source hz.1,?_⟩
  change 0<(D.rot j (D.c.symm (D.c z))).im
  rw [D.c.left_inv hz.1];exact hz.2

theorem convex:StarConvex ℝ (D.ordinate j) (half D j).source:=by
  have h:Convex ℝ D.c.source:=D.source.symm ▸ convex_ball _ _
  have p:Convex ℝ (D.area j):=by
    intro x hx y hy a b ha hb e
    refine ⟨h hx.1 hy.1 ha hb e,?_⟩
    change 0<(D.rot j _).im
    rw [combination _ _ _ _ e,add_im,smul_im,smul_im,smul_eq_mul,smul_eq_mul]
    rcases hb.eq_or_lt with rfl|k
    · rw [show a=1 by linarith,one_mul,zero_mul,add_zero];exact hx.2
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.2.le) (mul_pos k hy.2)
  exact p.starConvex (D.spike j)

theorem common:(D.side true).target∩(D.side false).target=(half D true).target ∪(half D false).target:=by
  rw [region,region];ext x
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨s,k⟩:=D.split a b
    cases s
    · exact .inr k
    exact .inl k
  exact fun v=>v.elim (fun h=>⟨D.common _ _ h,D.common _ _ h⟩) (fun h=>⟨D.common _ _ h,D.common _ _ h⟩)

theorem separated:Disjoint (half D true).target (half D false).target:=by
  apply Set.disjoint_left.mpr
  intro y h k
  have a:0<(D.rot true (D.c.symm y)).im:=h.2
  have b:0<(D.rot false (D.c.symm y)).im:=k.2
  simp [rot,dir] at a b
  linarith

theorem slit (h:In ((D.side true).target∩(D.side false).target) f):
    Exact ((D.side true).target∩(D.side false).target) f:=by
  rw [common] at h ⊢
  obtain ⟨a,k⟩:=cone (convex D true) (h.mono subset_union_left)
  obtain ⟨b,l⟩:=cone (convex D false) (h.mono subset_union_right)
  exact patch_exact (half D true).open_target (half D false).open_target h k l fun σ v=>
    (Set.disjoint_left.mp (separated D) (v (.single 0)).1 (v (.single 0)).2).elim

theorem disk {g:Raw X (n+2)}(h:In D.U g):Exact D.U g:=by
  rw [←D.cover] at h ⊢
  exact mayer (D.side true).open_target (D.side false).open_target h (cone (D.star true) (h.mono subset_union_left))
    (cone (D.star false) (h.mono subset_union_right)) (fun _=>slit D)

end SharpPeriods.PureHigher
end

noncomputable section
open CategoryTheory Set Filter
open scoped Classical Topology
namespace SharpPeriods.PureHigher
open PureCup PureGerms PureDisk PureSurface PureMeridian Cycles.Chains Cycles.Transport
variable {X Y:TopCat.{0}} {I:Type} {n:ℕ} (B:Cover X I) {f g:Raw X (n+1)}

open PureMarks
variable {A:Atlas X}{M:Finset X}(S:System A M){x:X}(j:x∈M)

include j in
theorem joint:W M∩(S.d x).full=(S.d x).U:=by
  ext y
  constructor
  · rintro ⟨m,k⟩;exact ⟨k,fun h=>m (((mem_singleton_iff.mp h).trans (S.patch x).center).symm ▸ j)⟩
  exact fun t=>⟨S.punctures x t,t.1⟩

theorem union:W M∪(S.d x).full=W (M.erase x):=by
  ext y;constructor
  · exact fun z=>z.elim (fun v t=>v (Finset.mem_of_mem_erase t)) (fun v=>S.avoid _ (subset_closure v))
  intro t
  by_cases h:y=x
  · subst y;exact Or.inr (S.patch x).mem
  exact Or.inl (fun k=>t (Finset.mem_erase.mpr ⟨h,k⟩))

include j S in
theorem add [T1Space X] {g:Raw X (n+2)}(h:In (W M) g):
    ∃r:Raw X (n+2),In (W (M.erase x)) r ∧ EqIn (W M) r g:=by
  rw [←union S]
  apply extend_class (opens M) (S.d x).c.open_target h
  rw [joint S j]
  exact disk _ (h.mono (S.punctures _))

variable (A M) [RegularSpace X] [T1Space X]
include A in
theorem extends_all {g:Raw X (n+2)}(h:In (W M) g):
    ∃r:Raw X (n+2),diff r=0 ∧ EqIn (W M) r g:=by
  induction M using Finset.induction_on generalizing g with
  | empty=>exact ⟨g,funext fun σ=>h σ fun _=>by simp [W],fun _ _=>rfl⟩
  | @insert x M hx ih=>
    obtain ⟨s,p,q⟩:=add (select A (insert x M)).some (Finset.mem_insert_self x M) h
    rw [Finset.erase_insert hx] at p
    obtain ⟨r,l,d⟩:=ih p
    exact ⟨r,l,fun σ k=>(d σ (fun i y=>k i (Finset.mem_insert_of_mem y))).trans (q σ k)⟩

include A in
theorem surj (n:ℕ):Function.Surjective (cut (W M) (n+2)):=by
  intro x
  obtain ⟨f,h⟩:=exists_rep x
  obtain ⟨r,g,p⟩:=extends_all A M (g:=up f) (In.iff.mpr (by rw [raw_up,h.closed]))
  obtain ⟨v,d⟩:=exists_class g
  have k:=PureGerms.read (i (W M)) d
  have t:=eq_iff.mp p
  rw [raw_up] at t
  exact ⟨v,PureCup.unique k (show Reads (raw (W M) r) x from t.symm ▸ h)⟩

end SharpPeriods.PureHigher
