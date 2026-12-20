module

public import PeriodRelativeBettiComplex.Morphism

@[expose] public section

/-!
# Columnwise comparison by simultaneous lifting of two boundary equations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

namespace Rows.Hom

variable {R S : Rows} (f : R.Hom S) (h : ∀ i, (f.atRow i).Quasi) {k : ℤ}

include h

theorem shorten {n : ℕ} {x : R.V} {y : S.V} (hx : x ∈ R.total.cycles k) (hy : y ∈ S.grade (k+1))
    (hd : S.d y = f.map x) (e : R.short (n+1) x) (g : S.short (n+1) y) :
    ∃ a ∈ R.grade (k+1), ∃ b ∈ S.grade (k+1+1), R.short n (x-R.d a) ∧ S.short n (y-f.map a-S.d b) := by
  have hy' : sign n • y n ∈ (S.row n).grade (k-↑n+1) := by
    rw [show k-↑n+1 = k+1-↑n by omega]
    exact Submodule.smul_mem _ _ (hy n)
  have hd' : (S.row n).d (sign n • y n) = f.atRow n (x n) := by
    rw [map_smul,← S.short_top g,hd,apply]
  obtain ⟨a,ha,da,b,hb,db⟩ := (h n).lift (R.highest hx e) hy' hd'
  let u := R.unit n (sign n • a)
  let v := S.unit n b
  have hu : u ∈ R.grade (k+1) := by
    refine R.unit_grade (Submodule.smul_mem _ _ ?_)
    rwa [show k+1-↑n = k-↑n+1 by omega]
  have hv : v ∈ S.grade (k+1+1) := by
    apply S.unit_grade
    rwa [show k+1+1-↑n = k-↑n+1+1 by omega]
  refine ⟨u,hu,v,hv,R.kill e da,?_⟩
  have hs := S.unit_short n b
  apply S.short_cut (S.short_sub (S.short_sub g (f.short (R.unit_short n (sign n • a)))) (S.short_d hs))
  rw [Pi.sub_apply,Pi.sub_apply,S.short_top hs,apply,unit_self,unit_self,db,Map.smul,
    smul_sub,smul_smul,sign_sq,one_smul,sub_self]

theorem compare_short (n : ℕ) {x : R.V} {y : S.V} (hx : x ∈ R.total.cycles k) (hy : y ∈ S.grade (k+1))
    (hd : S.d y = f.map x) (e : R.short n x) (g : S.short n y) :
    ∃ a ∈ R.grade (k+1), R.d a = x ∧ y - f.map a ∈ S.total.bounds (k+1) := by
  induction n generalizing x y with
  | zero =>
    have ha : x = 0 := funext fun i => e i (Nat.zero_le _)
    have hb : y = 0 := funext fun i => g i (Nat.zero_le _)
    exact ⟨0,Submodule.zero_mem _,by simp [ha],by simp [hb]⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb,h₁,h₂⟩ := f.shorten h hx hy hd e g
    have hy' : S.d b ∈ S.total.bounds (k+1) := ⟨b,hb,rfl⟩
    have hz := (R.total.cycles k).sub_mem hx (R.total.closed k ⟨a,ha,rfl⟩)
    have hw := (S.grade _).sub_mem ((S.grade _).sub_mem hy (f.map.graded ha)) (S.total.closed _ hy').1
    have he : S.d (y - f.map a - S.d b) = f.map (x - R.d a) := by
      rw [map_sub,map_sub,hd,S.twice,sub_zero,Map.sub]
      exact congrArg (f.map x - ·) (f.map.commutes a)
    obtain ⟨u,hu,du,hv⟩ := ih hz hw he h₁ h₂
    refine ⟨u+a,Submodule.add_mem _ hu ha,by rw [map_add,du,sub_add_cancel],?_⟩
    rw [Map.add,show y - (f.map u + f.map a) = (y - f.map a - S.d b - f.map u) + S.d b by abel]
    exact Submodule.add_mem _ hv hy'

theorem solve {x : R.V} {y : S.V} (hx : x ∈ R.total.cycles k) (hy : y ∈ S.grade (k+1))
    (hd : S.d y = f.map x) : ∃ a ∈ R.grade (k+1), R.d a = x ∧ y - f.map a ∈ S.total.bounds (k+1) :=
  f.compare_short h (k.toNat+2) hx hy hd (R.short_grade hx.1 (by omega)) (S.short_grade hy (by omega))

theorem quasi : f.map.Quasi := by
  intro k
  constructor
  · rintro x hx ⟨y,hy,hd⟩
    obtain ⟨a,ha,hx,_⟩ := f.solve h hx hy hd
    exact ⟨a,ha,hx⟩
  intro y hy
  have hz : S.d y = f.map 0 := hy.2.trans f.map.zero.symm
  have he : y ∈ S.grade (k-1+1) := by rw [sub_add_cancel];exact hy.1
  obtain ⟨a,ha,da,hr⟩ := f.solve h (Submodule.zero_mem (R.total.cycles (k-1))) he hz
  rw [sub_add_cancel] at ha hr
  exact ⟨a,⟨ha,da⟩,hr⟩

end Rows.Hom

end SharpPeriods.Hyperdescent
