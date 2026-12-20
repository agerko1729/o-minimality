module

public import PeriodAlgebraicBundleRelative.Forms
public import PeriodFormalConnection.Cartan

@[expose] public section

/-! # Gauss–Manin family of a submersion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
attribute [local instance] scalar
variable {B}
def Submersive := ∀ i : Fin n, ∃ δ : Derivation ℂ R R,
  ∀ j, δ (t R D j) = if i = j then 1 else 0

variable (δ : Derivation ℂ R R)
def tangent : Homotopy.Tangent ℂ R R :=
  ⟨AlgHom.id _ _,δ.toLinearMap.toAddMonoidHom,δ.map_algebraMap,δ.leibniz⟩
def ins : Module.End R (Forms ℂ R) where
  toFun v k := (tangent R δ).interior (k+1) (v (k+1))
  map_add' _ _ := funext fun _ => map_add ((tangent R δ).interior _) _ _
  map_smul' _ _ := funext fun _ => (tangent R δ).interior_scale _ _

theorem interior (k : ℕ) (z : R) (u : Omega ℂ R k) :
    (tangent R δ).interior (k+1) (wedge ℂ z k u) =
    δ z • u - Homotopy.raise ℂ z k ((tangent R δ).interior k u) := by
  obtain ⟨v,rfl⟩ := symbol_surj ℂ u
  let F := tangent R δ
  have h (w : Word R k) : F.interior (k+1) (wedge ℂ z k (symbol ℂ w)) =
      δ z • symbol ℂ w - Homotopy.raise ℂ z k (F.interior k (symbol ℂ w)) := by
    rw [wedge_apply];exact F.interior_cons _ _
  simp only [project_sum,map_sum,map_smul,Homotopy.Tangent.interior_scale,Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h,smul_sub]
  exact congrArg₂ (·-·) (smul_comm (v w) (δ z) _) rfl

theorem contraction (z : R) (u : Forms ℂ R) :
    ins R δ (wedge' R z u) = δ z • u - wedge' R z (ins R δ u) := by
  funext k
  cases k <;> exact interior R δ _ _ _

def contractions (h : Submersive R D) : Contractions (π B R) (ω R D) where
  ins i := (ins R (h i).choose).restrictScalars ℂ
  kill := killed R D
  contraction i j v := by
    change Forms ℂ R at v
    have hz : (0:R) • v = 0 := funext fun k => zero_smul R (v k)
    have e := contraction R (h i).choose (t R D j) v
    rw [(h i).choose_spec j,ite_smul,one_smul R v,hz] at e
    exact e

abbrev act (L : Type) [CommRing L] [Algebra ℂ L] [Algebra L R] [IsScalarTower ℂ L R] : Act B (total L R) :=
  (mult L R).comp (IsScalarTower.toAlgHom ℂ B R)
theorem leibniz' (b : B) (v : (absolute R).E) :
    (absolute R).d (act (B := B) R ℂ b v) =
    expand (ω R D) (fun i => act (B := B) R ℂ (diff D i b) v) + act (B := B) R ℂ b ((absolute R).d v) := by
  change differential ℂ R (embed B R b • v) =
    (∑ i, wedge' R (t R D i) (embed B R (diff D i b) • v)) + embed B R b • differential ℂ R v
  funext k
  rw [Pi.add_apply,Finset.sum_apply]
  cases k with
  | zero =>
    change (0 : Omega ℂ R 0) = (∑ _i : Fin n,0) + embed B R b • 0
    rw [Finset.sum_const_zero,smul_zero,add_zero]
  | succ k =>
    change d ℂ R k (embed B R b • v k) = _ + embed B R b • d ℂ R k (v k)
    rw [leibniz,add_comm (embed B R b • d ℂ R k (v k)),wedge_expand R D]
    rfl

def family (h : Submersive R D) : Family D (absolute R) (total B R) where
  π := π B R
  ω := ω R D
  onto := surjective B R
  kill := killed R D
  anti i := d_raise R (t R D i)
  exact := kernel R D
  first := (contractions R D h).first
  second := (contractions R D h).second
  act := act R ℂ
  rel := act R B
  project b v := map_smul (reduce B R) (embed B R b) v
  wedge b i v := (map_smul (wedge' R (t R D i)) (embed B R b) v).symm
  product := leibniz' R D

end SharpPeriods.AlgebraicBundleRelative


end

/-! ## Functoriality for arbitrary morphisms over the base -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.AlgebraicBundleRelative

open AlgebraicBundleLine AlgebraicBundleGM DeRham
variable (B R : Type) [CommRing B] [Algebra ℂ B] [CommRing R] [Algebra ℂ R]
    [Algebra B R] [IsScalarTower ℂ B R] {n : ℕ} (D : Coframe.Coordinates ℂ B (Fin n))
attribute [local instance] scalar
variable {B R} {S : Type} [CommRing S] [Algebra ℂ S] [Algebra B S] [IsScalarTower ℂ B S]
    (f : R →ₐ[B] S)
abbrev abs := f.restrictScalars ℂ
def transform : Forms B R →ₗ[ℂ] Forms B S where
  toFun v k := pull f k (v k)
  map_add' _ _ := funext fun k => map_add (pull f k) _ _
  map_smul' c v := funext fun k => by
    change pull f k (c • v k) = c • pull f k (v k)
    rw [← IsScalarTower.algebraMap_smul R c,pull_smul,
      show f (algebraMap ℂ R c) = algebraMap ℂ S c from (abs f).commutes _,IsScalarTower.algebraMap_smul]

def morph : Map (total B R) (total B S) where
  f := transform f
  chain v := by
    funext k;cases k with
    | zero => exact (map_zero (pull f 0)).symm
    | succ k => exact (pull_d f k _).symm

theorem project_natural (k) (x : Omega ℂ R k) :
    forget B S k (pull (abs f) k x) = pull f k (forget B R k x) := by
  obtain ⟨w,rfl⟩ := symbol_surj ℂ x
  simp only [project_sum,map_sum,pull_smul,map_smul,forget_symbol,pull_symbol]
  rfl
omit [Algebra ℂ B] [Algebra ℂ R] [IsScalarTower ℂ B R] [Algebra ℂ S] [IsScalarTower ℂ B S] in
theorem wedge_natural (k : ℕ) (b : R) (x : Omega B R k) :
    pull f (k+1) (wedge B b k x) = wedge B (f b) k (pull f k x) := by
  have eq := DeRham.pull_d f k (b • x)
  rw [leibniz,map_add,pull_smul,pull_d,pull_smul,leibniz] at eq
  exact add_left_cancel eq

theorem compatible (h : Submersive R D) (k : Submersive S D) :
    (family R D h).Compatible (family S D k) (morph (abs f)) (morph f) where
  projection v := funext fun j => project_natural f j (v j)
  exterior i v := by
    funext j;cases j with
    | zero => exact (map_zero (pull (abs f) 0)).symm
    | succ j =>
      have he : abs f (t R D i) = t S D i := f.commutes _
      exact (he ▸ wedge_natural (abs f) j (t R D i) (v j)).symm
  algebra b v := by
    funext j
    have he : abs f (embed B R b) = embed B S b := f.commutes _
    exact (he ▸ pull_smul (abs f) j (embed B R b) (v j)).symm

end SharpPeriods.AlgebraicBundleRelative
