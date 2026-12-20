module

public import PeriodRelativeBettiStack.Differential
public import PeriodRelativeBettiStack.Classes
public import PeriodRelativeBettiStack.Solve

@[expose] public section

/-!
# The stacked augmentation computes the original homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

open CategoryTheory Cycles.Chains
theorem Block.Hom.onto {G : Diagram.Shape} {A B : Block G} (f : A.Hom B) (q : ∀ i, (f.map i).Quasi)
    {k : ℤ} (hr : A.nil k) (hs : B.nil (k+1)) {y : B.V} (hy : y ∈ B.grade k) (dy : B.d y = 0) :
    ∃ a ∈ A.grade k, A.d a = 0 ∧ ∃ b ∈ B.grade (k+1), B.d b = y - f.total a := by
  have h := f.solve (k := k-1) q (by rwa [sub_add_cancel]) (by rwa [sub_add_cancel])
    (Submodule.zero_mem (A.grade (k-1))) (y := y) (by rwa [sub_add_cancel]) (map_zero _) (by rw [dy,map_zero])
  rwa [sub_add_cancel] at h

namespace Tower
variable {G : Diagram.Shape} {S : Diagram.System G} (D : Tower S) (N : ℕ)

abbrev Target := ∀ (c : Column G), c.2 < N → C((D.fragment N).atCol c,S.X c.1)
variable (a : D.Target N)
abbrev read := fun i => a (slot G N i) (slot_le G N i)

theorem project_pack (h : 0 < N) (ha : ∀ i, a (i,0) h = D.first i) (z : D.grid.V) :
    project S (D.system N) (D.read N a) (D.pack N z) = reorder S (D.lower.total z) := by
  classical
  funext n
  let u (c : Column G) (hc : c.2 < N) : S.Layer n :=
    if c.2 = 0 then Pi.single c.1 (mapping (a c hc) n (D.extract N c z n)) else 0
  rw [project_apply]
  change (∑ j, u (slot G N j) (slot_le G N j)) = _
  rw [sum_slot]
  have ht (i : G.Node) : (∑ t : Fin N, u (i,t.val) t.isLt) = u (i,0) h := by
    rw [Pair.sum_place (fun t h' => u (i,t) h') 0 (fun _ _ hn => ite_eq_right hn),dite_eq_left h]
  simp only [ht]
  funext i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · simp only [u,ite_true,Pi.single_eq_same,ha]
    exact (D.lower_apply z i n).symm
  · intro j _ hj
    simp [u,hj.symm]
  simp

theorem lift_cycle {k : ℕ} (hk : k < N) {z : (D.system N).Total} (hz : z ∈ (D.system N).cycles k) :
    ∃ x ∈ D.grid.grade k, D.grid.d x = 0 ∧ D.pack N x = z := by
  obtain ⟨x,hx,rfl⟩ := D.pack_onto N hz.1
  refine ⟨x,hx,D.pack_zero N (by omega) (D.grid.lowers hx) ?_,rfl⟩
  rw [← D.pack_d N (by omega) hx]
  exact hz.2

theorem positive {k : ℕ} (hk : k+2 ≤ N) : 0 < N := by omega

variable {k : ℕ} (hk : k+2 ≤ N) (ha : ∀ i, a (i,0) (positive N hk) = D.first i)
  (hc : S.Cancel) (hd : (D.system N).Cancel) (he : ∀ i, (D.obj i).Exact)
include hk ha

theorem cycle : ∀ {z}, z ∈ (D.system N).cycles k → project S (D.system N) (D.read N a) z ∈ S.cycles k := by
  have p := D.project_pack N a (by omega) ha
  let f := D.lower
  intro z hz
  obtain ⟨x,hx,dx,rfl⟩ := D.lift_cycle N (by omega) hz
  rw [p]
  refine ⟨(reorder_grade S _ _).mpr (f.graded hx),?_⟩
  change S.diff _ = 0
  rw [← reorder_d,D.lower.commutes,dx,map_zero,map_zero]

theorem bound : ∀ {z}, z ∈ (D.system N).boundaries k → project S (D.system N) (D.read N a) z ∈ S.boundaries k := by
  have p := D.project_pack N a (by omega) ha
  let f := D.lower
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨x,hx,rfl⟩ := D.pack_onto N hz
  rw [D.pack_d N (by omega) hx,p,← D.lower.commutes,reorder_d]
  exact ⟨_,(reorder_grade S _ _).mpr (f.graded hx),rfl⟩

include hc hd he

theorem inj : ∀ {z}, z ∈ (D.system N).cycles k → project S (D.system N) (D.read N a) z ∈ S.boundaries k →
    z ∈ (D.system N).boundaries k := by
  have p := D.project_pack N a (by omega) ha
  let f := D.lower
  have q := fun i => D.quasi i (he i)
  rintro z hz ⟨v,hv,hz'⟩
  obtain ⟨x,hx,dx,rfl⟩ := D.lift_cycle N (by omega) hz
  obtain ⟨y,rfl⟩ := (reorder S).surjective v
  rw [p,← reorder_d] at hz'
  have hy : y ∈ (original S).grade (↑k+1) := (reorder_grade S _ _).mp hv
  obtain ⟨b,hb,db,_⟩ := f.solve (k := (k:ℤ)) q (D.nil N hd _ (by omega)) (original_nil S hc _) hx hy dx
    ((reorder S).injective hz')
  exact ⟨D.pack N b,D.pack_grade N (k := k+1) hb,by rw [D.pack_d N (by omega) hb,db]⟩

theorem surj : ∀ {v}, v ∈ S.cycles k → ∃ z ∈ (D.system N).cycles k, S.same k v (project S (D.system N) (D.read N a) z) := by
  have p := D.project_pack N a (by omega) ha
  let f := D.lower
  have q := fun i => D.quasi i (he i)
  intro v hv
  obtain ⟨y,rfl⟩ := (reorder S).surjective v
  have dy : (original S).d y = 0 := by
    apply (reorder S).injective
    rw [reorder_d,map_zero]
    exact hv.2
  obtain ⟨b,hb,db,c,hc',dc⟩ := f.onto (k := k) q (D.nil N hd _ (by omega)) (original_nil S hc _)
    ((reorder_grade S k y).mp hv.1) dy
  have he' : (D.system N).diff (D.pack N b) = 0 := by rw [D.pack_d N (by omega) hb,db,map_zero]
  have hc'' : reorder S c ∈ S.grade (k+1) := (reorder_grade S (k+1) c).mpr hc'
  have hd' : S.diff (reorder S c) = reorder S y - project S (D.system N) (D.read N a) (D.pack N b) := by
    rw [p,← reorder_d,dc,map_sub]
  exact ⟨D.pack N b,⟨D.pack_grade N (k := k) hb,he'⟩,_,hc'',hd'⟩

theorem computes : Computes S (D.system N) (D.read N a) k :=
  ⟨D.cycle N a hk ha,D.bound N a hk ha,D.inj N a hk ha hc hd he,D.surj N a hk ha hc hd he⟩

end Tower

end SharpPeriods.Hyperdescent.Stack
