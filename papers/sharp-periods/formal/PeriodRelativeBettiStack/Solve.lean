module

public import PeriodRelativeBettiStack.Block

@[expose] public section

/-!
# Lifting a total boundary equation by killing all columns of greatest height
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Stack

open scoped BigOperators

namespace Block.Hom
variable {G : Diagram.Shape} {R S : Block G} (f : R.Hom S)
  (q : ∀ i, (f.map i).Quasi) {k : ℤ}
include q

theorem shorten {n : ℕ} {x : R.V} {y : S.V}
    (hx : x ∈ R.grade k) (hy : y ∈ S.grade (k+1)) (he : R.d x = 0) (hd : S.d y = f.total x)
    (u : R.short (n+1) x) (v : S.short (n+1) y) :
    ∃ a ∈ R.grade (k+1), ∃ b ∈ S.grade (k+1+1), R.short n (x-R.d a) ∧ S.short n (y-f.total a-S.d b) := by
  have hh (i : G.Node) : ∃ a ∈ (R.row i).grade (k+1-G.level i),
      ∃ b ∈ (S.row i).grade (k+1+1-G.level i), (n+1 ≤ G.level i → a=0 ∧ b=0) ∧
        (n ≤ G.level i → G.sign i • (R.row i).d a = x i ∧ G.sign i • (S.row i).d b = y i - f.map i a) := by
    by_cases hi : n = G.level i
    swap
    · refine ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,fun _ => ⟨rfl,rfl⟩,fun h => ?_⟩
      have e : n+1 ≤ G.level i := by omega
      simp [u i e,v i e]
    have h₁ : x i ∈ (R.row i).cycles (k-G.level i) := by
      refine ⟨hx i,?_⟩
      have hz := (R.diagonal u i hi.le).symm.trans (congrFun he i)
      exact (smul_eq_zero.mp hz).resolve_left (by simp [Diagram.Shape.sign])
    have h₂ : G.sign i • y i ∈ (S.row i).grade (k-↑(G.level i)+1) := by
      rw [show k-↑(G.level i)+1=k+1-↑(G.level i) by omega]
      exact Submodule.smul_mem _ _ (hy i)
    have h₃ : (S.row i).d (G.sign i • y i) = f.map i (x i) := by
      rw [map_smul,← S.diagonal v i hi.le,hd,apply]
    obtain ⟨a,ha,da,b,hb,db⟩ := (q i).lift h₁ h₂ h₃
    rw [show k-↑(G.level i)+1=k+1-↑(G.level i) by omega] at ha
    rw [show k-↑(G.level i)+1+1=k+1+1-↑(G.level i) by omega] at hb
    refine ⟨G.sign i • a,Submodule.smul_mem _ _ ha,b,hb,by omega,fun _ => ?_⟩
    simp only [map_smul,da,db,smul_sub,smul_smul,G.sign_sq,one_smul,and_self]
  choose a ha b hb e₁ e₂ using hh
  have h₁ : R.short (n+1) a := fun i hi => (e₁ i hi).1
  have h₂ : S.short (n+1) b := fun i hi => (e₁ i hi).2
  refine ⟨a,ha,b,hb,fun i hi => ?_,fun i hi => ?_⟩
  · rw [Pi.sub_apply,R.diagonal h₁ i hi,(e₂ i hi).1,sub_self]
  rw [Pi.sub_apply,Pi.sub_apply,S.diagonal h₂ i hi,apply,(e₂ i hi).2,sub_self]

variable (hr : R.nil (k+1)) (hs : S.nil (k+1+1))
include hr hs

theorem finite (n : ℕ) {x : R.V} {y : S.V} (hx : x ∈ R.grade k) (hy : y ∈ S.grade (k+1))
    (he : R.d x = 0) (hd : S.d y = f.total x) (u : R.short n x) (v : S.short n y) :
    ∃ a ∈ R.grade (k+1), R.d a = x ∧ ∃ b ∈ S.grade (k+1+1), S.d b = y - f.total a := by
  induction n generalizing x y with
  | zero =>
    have ex : x = 0 := funext fun i => u i (Nat.zero_le _)
    have ey : y = 0 := funext fun i => v i (Nat.zero_le _)
    exact ⟨0,Submodule.zero_mem _,by simp [ex],0,Submodule.zero_mem _,by simp [ey]⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,h₁,h₂⟩ := f.shorten q hx hy he hd u v
    have hz := (R.grade k).sub_mem hx (R.drops ha)
    have hw := (S.grade _).sub_mem ((S.grade _).sub_mem hy (f.graded ha)) (S.drops hb)
    have he' : R.d (x-R.d a) = 0 := by rw [map_sub,he,hr _ ha,sub_zero]
    have hd' : S.d (y-f.total a-S.d b) = f.total (x-R.d a) := by
      rw [map_sub,map_sub,hd,hs _ hb,sub_zero,map_sub,commutes]
    obtain ⟨z,hz',dz,w,hw',dw⟩ := ih hz hw he' hd' h₁ h₂
    refine ⟨z+a,Submodule.add_mem _ hz' ha,by rw [map_add,dz,sub_add_cancel],
      w+b,Submodule.add_mem _ hw' hb,?_⟩
    rw [map_add,map_add,dw]
    abel

theorem solve {x : R.V} {y : S.V} (hx : x ∈ R.grade k) (hy : y ∈ S.grade (k+1))
    (he : R.d x = 0) (hd : S.d y = f.total x) :
    ∃ a ∈ R.grade (k+1), R.d a = x ∧ ∃ b ∈ S.grade (k+1+1), S.d b = y - f.total a :=
  f.finite q hr hs (k.toNat+2) hx hy he hd (R.short_grade hx (by omega)) (S.short_grade hy (by omega))

end Block.Hom

end SharpPeriods.Hyperdescent.Stack
