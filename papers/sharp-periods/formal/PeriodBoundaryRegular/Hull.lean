module

public import PeriodBoundaryRegular.Gauge

@[expose] public section

/-!
# Finite jet determination of rational regular singularity
-/

namespace SharpPeriods.BoundaryRegular

open Set Function Filter Topology Matrix CurveTest CurveTest.DiscGerm BoundaryLattice

set_option autoImplicit false

noncomputable section

/-!
## A uniform order for the differential hull of the standard lattice
-/

section d4hull

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable {A : Sq K r} {P : Submodule O (Row K r)}

def hull (A : Sq K r) := sInf {Q : Submodule O (Row K r) | standard r≤Q ∧ (connection A).Stable Q}

theorem hull_min (h : standard r≤P) (hs : (connection A).Stable P) : hull A≤P := sInf_le ⟨h,hs⟩
theorem includes (A : Sq K r) : standard r≤hull A := le_sInf fun _ h=>h.1
theorem hull_full (A : Sq K r) : Nearby.Full X (hull A) := by
  intro x; obtain ⟨k,hk⟩ := full r x
  exact ⟨k,includes A hk⟩
theorem hull_stable (A : Sq K r) : (connection A).Stable (hull A) := by
  intro x hx
  apply Submodule.mem_sInf.mpr
  exact fun U h=>h.2 (hull_min h.1 h.2 hx)

theorem enlarge_stable (hs : (connection A).Stable P) (k : ℕ) : (connection A).Stable (enlarge P (X^k)) := by
  intro x hx
  have hn := pow_ne_zero k prime.ne_zero
  have hm := (enlarge_iff _ hn _).mp hx
  apply (enlarge_iff _ hn _).mpr
  have he := (connection A).step_pow k 0 x
  simp only [zero_add,EulerOp.apply_step,map_zero,zero_smul,sub_zero] at he
  exact he ▸ P.sub_mem (hs hm) (P.smul_mem _ hm)

theorem hull_finite (h : Nearby.Regular (connection A)) : (hull A).FG := by
  obtain ⟨P,_,hp,hu,hs⟩ := h
  obtain ⟨k,hk⟩ := Nearby.uniform (finite r) fun x _=>hu x
  have he : standard r≤enlarge P (X^k) := fun x hx=>
    (enlarge_iff _ (pow_ne_zero k prime.ne_zero) _).mpr (hk (lower_mem _ _ hx))
  exact (hp.map _).of_le (hull_min he (enlarge_stable hs.stable k))

def initial (A : Sq K r) (q : List ℚ) := Submodule.span O
  {y : Row K r | ∃ x∈standard r, ∃i:ℕ, i≤q.length ∧ (connection A).run (q.take i) x=y}

theorem initial_mem (A : Sq K r) (q : List ℚ) (i : ℕ) (hi : i≤q.length)
    {x : Row K r} (hx : x∈standard r) : (connection A).run (q.take i) x∈initial A q :=
  Submodule.subset_span ⟨x,hx,i,hi,rfl⟩

theorem initial_standard (A : Sq K r) (q : List ℚ) : standard r ≤ initial A q :=
  fun _ hx=>initial_mem A q 0 (Nat.zero_le _) hx

theorem initial_le (A : Sq K r) (q : List ℚ) : initial A q ≤ hull A := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,i,_,rfl⟩
  exact (connection A).run_mem (hull_stable _) _ (includes _ hx)

theorem initial_mod {q : List ℚ} (h : (connection A).Tame (hull A) q) :
    hull A ≤ initial A q ⊔ lower (hull A) X := by
  let M := initial A q ⊔ lower (hull A) X
  let D := connection A
  have hu : initial A q≤M := le_sup_left
  have hv : lower (hull A) X≤M := le_sup_right
  have hs : MapsTo D.op (initial A q) M := by
    apply (ops A).deriv_span (i:=()) hu
    rintro _ ⟨x,hx,i,hi,rfl⟩
    by_cases he : i<q.length
    · have hh := hu (initial_mem A q (i+1) he hx)
      rw [List.take_succ_eq_append_getElem he,EulerOp.run_append] at hh
      change D.op _ - D.constants q[i] • D.run (q.take i) x∈M at hh
      have hh' := M.add_mem hh (M.smul_mem (D.constants q[i]) (hu (initial_mem A q i hi hx)))
      rwa [sub_add_cancel] at hh'
    rw [List.take_of_length_le (le_of_not_gt he)]
    exact hv (D.lower_stable h.stable (h.factors (includes _ hx)))
  apply hull_min ((initial_standard _ _).trans hu)
  intro x hx
  obtain ⟨u,hu,v,hv',rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact M.add_mem (hs hu) (hv (D.lower_stable h.stable hv'))

private theorem descend {L U : Submodule O (Row K r)} (h : U ≤ L ⊔ lower U X) {k : ℕ}
    (g : lower U (X^k) ≤ L) : U ≤ L := by
  induction k with
  | zero => intro x hx;simpa only [pow_zero,one_smul] using g (lower_mem _ _ hx)
  | succ k ih =>
    apply ih
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨a,ha,_,⟨b,hb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (h hx)
    change X^k • (a + X • b) ∈ L
    rw [smul_add,←mul_smul,←pow_succ]
    exact L.add_mem (L.smul_mem _ ha) (g (lower_mem _ _ hb))

theorem determined (h : Nearby.Regular (connection A)) :
    ∃q : List ℚ,q.length=r ∧ (connection A).Tame (hull A) q ∧ hull A=initial A q := by
  have hf := hull_finite h
  obtain ⟨q,hr,hq⟩ := exponents h hf (hull_full A) (hull_stable A)
  obtain ⟨k,hk⟩ := Nearby.uniform hf fun x _=>full r x
  exact ⟨q,hr,hq,le_antisymm (descend (initial_mod hq) (hk.trans (initial_standard A q))) (initial_le _ _)⟩

end d4hull

/-!
## The pole bound is the product of the coefficient order and the rank
-/

section d4pole

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable {A : Sq K r} {P : Submodule O (Row K r)}

abbrev t := inc X
def Bound (m : ℕ) (A : Rect K r s) := ∃H:Rect O r s,t^m • A=H.map inc
def level (r m : ℕ) := enlarge (standard r) (X^m)
theorem member {x : Row K r} {m : ℕ} : x∈level r m ↔ X^m • x∈standard r :=
  enlarge_iff _ (pow_ne_zero m prime.ne_zero) x

@[simp] theorem level_zero : level r 0 = standard r := by ext x;simp [member]
theorem level_mono : Monotone (level r) := fun _ _ h _ hx=>member.mpr (Nearby.increase (member.mp hx) h)
theorem member' {x : Row K r} {m : ℕ} : x∈level r m ↔ t^m • x∈standard r := by
  rw [member,←IsScalarTower.algebraMap_smul K, map_pow]

theorem bounded (B : Rect K r s) : ∃m,Bound m B := by
  have hh (i : Fin r) : ∀ᶠ m in atTop,B.row i∈level s m := by
    obtain ⟨k,hk⟩ := full s (B.row i)
    exact (eventually_ge_atTop k).mono fun _ hm=>level_mono hm (member.mpr hk)
  obtain ⟨m,hm⟩ := (eventually_all.mpr hh).exists
  choose V hV using fun i=>member'.mp (hm i)
  exact ⟨m,V,Matrix.ext (fun i j => (congrFun (hV i) j).symm)⟩

variable {m k : ℕ} {x : Row K r}
theorem Bound.vec {U : Rect K r s} (h : Bound m U) (hx : x∈level r k) : x ᵥ* U ∈ level s (k+m) := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨y,hy⟩ := member'.mp hx
  apply member'.mpr
  rw [pow_add,mul_smul,←vecMul_smul,←smul_vecMul,hH,←hy,←embed_vec]
  exact ⟨_,rfl⟩

theorem level_euler (hx : x∈level r k) : (fun i=>euler.op (x i)) ∈ level r k := by
  have hz : (connection (0 : Sq K r)).Stable (standard r) := by
    have h := ((normal_iff (0 : Sq O r) {0}).mpr (by rw [Matrix.map_zero _ (map_zero _)];exact nil_labels ⟨1,by simp⟩)).tame.stable
    rwa [Matrix.map_zero _ (map_zero _)] at h
  have h := enlarge_stable hz k hx
  change (fun i=>euler.op (x i)) + x ᵥ* (0 : Sq K r) ∈ level r k at h
  rwa [vecMul_zero,add_zero] at h

theorem Bound.run (h : Bound m A) (q : List ℚ) (hx : x∈level r k) :
    (connection A).run q x ∈ level r (k+m*q.length) := by
  induction q generalizing k x with
  | nil => simpa [EulerOp.run] using hx
  | cons a q ih =>
    have hw := level_mono (r:=r) (Nat.le_add_right k m)
    have hv : (connection A).op x ∈ level r (k+m) :=
      (level r _).add_mem (hw (level_euler hx)) (h.vec hx)
    have hs : (connection A).step a x ∈ level r (k+m) := (level r _).sub_mem hv ((level r _).smul_mem _ (hw hx))
    rw [EulerOp.run,AddMonoidHom.comp_apply,List.length_cons,mul_add,mul_one,add_comm (m*q.length),←add_assoc]
    exact ih hs

theorem hull_bound (h : Nearby.Regular (connection A)) (hm : Bound m A) : hull A≤level r (m*r) := by
  obtain ⟨q,hq,_,he⟩ := determined h
  rw [he,initial,Submodule.span_le]
  rintro _ ⟨x,hx,i,hi,rfl⟩
  have hu : x∈level r 0 := by rwa [level_zero]
  apply level_mono _ (hm.run (q.take i) hu)
  simp only [zero_add,List.length_take,hq]
  exact Nat.mul_le_mul_left _ (min_le_right _ _)

end d4pole

/-!
## Finite jet determination of rational regular singularity
-/

section d4jet

open SharpPeriods.Lattice HolomorphicGerm
open scoped Classical CurveTest CurveTest.DiscGerm
variable {r s : ℕ}
variable {A : Sq K r} {P : Submodule O (Row K r)}

def Contact (j : ℕ) (B C : Rect K r s) := ∃H:Rect O r s, C-B = t^j • H.map inc
variable {m k : ℕ} {B : Sq K r}
theorem Contact.symm (h : Contact k A B) : Contact k B A := by
  obtain ⟨H,hH⟩ := h
  refine ⟨-H,?_⟩
  rw [Matrix.map_neg _ (map_neg _),smul_neg,←hH,neg_sub]

theorem Contact.bound (h : Contact k A B) (ha : Bound m A) : Bound m B := by
  obtain ⟨H,hH⟩ := ha
  obtain ⟨V,hV⟩ := h
  refine ⟨X^(m+k) • V + H,?_⟩
  rw [sub_eq_iff_eq_add.mp hV,smul_add,smul_smul,←pow_add,hH]
  ext i j
  simp only [Matrix.map_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,map_add,map_mul,map_pow]

theorem Contact.error (h : Contact (k+1) A B) {x : Row K r} (hx : x∈level r k) :
    (connection B).op x - (connection A).op x ∈ lower (standard r) X := by
  obtain ⟨H,hH⟩ := h
  obtain ⟨y,hy⟩ := member'.mp hx
  change ((fun i=>euler.op (x i)) + x ᵥ* B) - ((fun i=>euler.op (x i)) + x ᵥ* A)∈_
  rw [add_sub_add_left_eq_sub,←vecMul_sub,hH,vecMul_smul,pow_succ',mul_smul,←smul_vecMul,←hy,←embed_vec]
  change algebraMap O K X • _∈_
  rw [IsScalarTower.algebraMap_smul]
  exact lower_mem _ _ ⟨_,rfl⟩

theorem transfer {q : List ℚ} (ha : (connection A).Tame P q)
    (he : ∀x∈P,(connection B).op x - (connection A).op x ∈ lower P X) : (connection B).Tame P q := by
  let E := connection A
  let D := connection B
  have hs : D.Stable P := by
    intro x hx
    have h := P.add_mem (lower_le _ _ (he x hx)) (ha.stable hx)
    rwa [sub_add_cancel] at h
  have hq (p : List ℚ) (x : Row K r) (hx : x∈P) : D.run p x - E.run p x ∈ lower P X := by
    induction p generalizing x with
    | nil => simp [EulerOp.run]
    | cons a p ih =>
      have hstep : D.step a x - E.step a x ∈ lower P X := by
        rw [EulerOp.apply_step,EulerOp.apply_step,show D.constants=E.constants from rfl,sub_sub_sub_cancel_right]
        exact he x hx
      have hh := (lower P X).add_mem (D.run_mem (D.lower_stable hs) p hstep) (ih _ (E.step_mem ha.stable a hx))
      rw [map_sub,sub_add_sub_cancel] at hh
      exact hh
  refine ⟨hs,fun _ hx=>?_⟩
  have hh := (lower P X).add_mem (hq q _ hx) (ha.factors hx)
  rwa [sub_add_cancel] at hh

theorem preserves (hm : Bound m A) (hk : Contact (m*r+1) A B) (hr : Nearby.Regular (connection A)) :
    Nearby.Regular (connection B) ∧ hull B ≤ hull A := by
  obtain ⟨q,_,hq,_⟩ := determined hr
  have h := transfer hq fun x hx => lower_mono (includes A) X (hk.error (hull_bound hr hm hx))
  exact ⟨⟨_,q,hull_finite hr,hull_full A,h⟩,hull_min (includes A) h.stable⟩

theorem finite_jet (hm : Bound m A) (hk : Contact (m*r+1) A B) :
    (Nearby.Regular (connection A) ↔ Nearby.Regular (connection B)) ∧
    (Nearby.Regular (connection A) → hull A=hull B ∧
      ∀x∈hull A,(connection B).op x - (connection A).op x ∈ lower (hull A) X) := by
  have ha := preserves hm hk
  have hb := preserves (hk.bound hm) hk.symm
  exact ⟨⟨fun h=>(ha h).1,fun h=>(hb h).1⟩,
    fun h=>⟨le_antisymm (hb (ha h).1).2 (ha h).2,fun x hx=>lower_mono (includes A) X (hk.error (hull_bound h hm hx))⟩⟩

end d4jet

end
end SharpPeriods.BoundaryRegular
