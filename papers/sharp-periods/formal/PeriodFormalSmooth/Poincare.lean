module

public import PeriodHomotopy.NaturalRate
public import PeriodFormalSmooth.KernelAcyclic
public import PeriodHomotopy.Equivalence

@[expose] public section

/-!
# Constant moving maps have zero contraction

Naturality gives kernel-valued homotopies
when the composite with a quotient is fixed.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham SharpPeriods.Homotopy
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    [Algebra ℂ B] (f : A →ₐ[K] B)

def fixed : Motion K A B := ⟨fun _ => f,fun x => ⟨_,Curve.const (f x)⟩⟩

theorem rate_zero (a : A) (t : ℝ) : (fixed f).speed a t = 0 :=
  congrFun (((fixed f).curve a).unique (Curve.const (f a))) t

theorem symbol_zero {n : ℕ} (v : Word A n) (t : ℝ) : (fixed f).contraction n (symbol K v) t = 0 := by
  induction n with
  | zero => rw [Motion.contraction_empty]
  | succ n ih =>
    rw [← Fin.cons_self_tail v,Motion.contract_cons,rate_zero,ih,zero_smul,map_zero,sub_zero]

theorem contraction_zero {n : ℕ} (v : Omega K A n) : (fixed f).contraction n v = fun _ => 0 := by
  funext t
  induction v using Homotopy.induction with
  | h a w => rw [Motion.contract_scale,symbol_zero,smul_zero]
  | hadd x y hx hy => simp only [Motion.add_contraction,hx,hy,add_zero]

variable [Algebra ℂ K] [IsScalarTower ℂ K B] {I : Ideal A} {J : Ideal B} {n : ℕ}

theorem finite_zero (u : Omega K A n) : (fixed f).operator n u = 0 := by
  have h := (fixed f).moment u
  rw [contraction_zero] at h
  exact h.unique Moment.zero

theorem complete_zero (h : (fixed f).Along I J) (u : Completed K I n) : (fixed f).complete h n u = 0 := by
  refine Adic.ext fun r => ⟨0,?_,Adic.zero J r⟩
  have he := (fixed f).lifts h (Adic.lifts I r u)
  rwa [finite_zero] at he

variable [Algebra ℂ A] [IsScalarTower ℂ K A] (P : Shrink f) (F : Motion K A A)
    (he : ∀ t, f.comp (F.point t) = f)

include he in
omit [Algebra ℂ K] [Algebra ℂ B] [IsScalarTower ℂ K A] [IsScalarTower ℂ K B] in
theorem remains (J : Ideal B) : F.Along (J.comap f) (J.comap f) := by
  intro t x hx
  change (f.comp (F.point t)) x ∈ J
  rw [he]
  exact hx

def contract (J : Ideal B) (hl : F.point 0 = P.map) (hr : F.point 1 = AlgHom.id K A) : Contraction f J P where
  lower n := F.complete (remains f F he J) (n+1)
  degree_zero x hx := by
    have h := F.homotopy (remains f F he J) x
    simp only [hl,hr,transfer_id,hx,map_zero,next,AddMonoidHom.zero_apply,add_zero,sub_eq_zero] at h
    exact (P.single x _).trans h.symm
  primitive n x hx := by
    have h := F.homotopy (remains f F he J) x
    simp only [hl,hr,transfer_id,hx,map_zero,add_zero,next] at h
    exact h.symm.trans (congrArg (x - ·) (P.single x _).symm)
  kernel n x := by
    let L := fixed (AlgHom.id K B)
    have hL : L.Along J J := fun _ => le_rfl
    have hq : Square F L f f := he
    exact (hq.completion (remains f F he J) hL le_rfl le_rfl x).trans (complete_zero _ _ _)
  continuous n r x hx := (F.preserves (remains f F he J) (n+1)).vanishes hx

end SharpPeriods.FormalSmooth

end

/-!
## Relative formal Poincaré lemma for a smooth algebra

Restriction from any polynomial presentation
to a formally smooth algebra is surjective on
completed differential forms and has acyclic
kernel. The ideal in the target is arbitrary.
-/

noncomputable section

set_option autoImplicit false

open SharpPeriods.DeRham SharpPeriods.Homotopy
open scoped Classical

namespace SharpPeriods.FormalSmooth

variable {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    [Algebra ℂ K] [Algebra ℂ B] [IsScalarTower ℂ K B] {ι : Type} (p : MvPolynomial ι K →ₐ[K] B)
    (P : Shrink p) (J : Ideal B)

def interpolation : Motion K (MvPolynomial ι K) (MvPolynomial ι K) :=
  ⟨interpolate P.map (AlgHom.id _ _),varies P.map (AlgHom.id _ _)⟩

theorem secure (t : ℝ) : p.comp ((interpolation p P).point t) = p := by
  apply MvPolynomial.algHom_ext
  intro a
  have he (u : MvPolynomial ι K) : p (P.map u) = p u := DFunLike.congr_fun P.fixed u
  have hj (u : MvPolynomial ι K) : p ((t:ℂ) • u) = (t:ℂ) • p u := (p.restrictScalars ℂ).toLinearMap.map_smul _ _
  simp only [AlgHom.comp_apply,interpolation,interpolate_X,mix,AlgHom.id_apply,map_add,hj,map_sub,he,sub_self,smul_zero,add_zero]

def contraction : Contraction p J P :=
  contract p P (interpolation p P) (secure p P) J (start ..) (finish ..)

theorem poincare [Algebra.FormallySmooth K B] (hp : Function.Surjective p) :
    (∀ n, Function.Surjective (project p J n)) ∧ Acyclic p J :=
  ⟨surjective p hp J,(contraction p (exists_shrink p hp).some J).acyclic⟩

end SharpPeriods.FormalSmooth