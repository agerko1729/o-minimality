module

public import PeriodHomotopy.NaturalRate
public import PeriodFormalConnection.Adic

@[expose] public section

/-! # Contraction in a commutative square of affine algebras -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Homotopy.Tangent

variable {K A B C D : Type} [CommRing K] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K C] [Algebra K D]
    (F : Tangent K A B) (G : Tangent K C D) {n : ℕ}

theorem empty (v : Word A 0) : F.interior 0 (symbol K v) = 0 := F.interior_symbol v

theorem contract_word (a : A) (v : Word A n) : F.interior (n+1) (symbol K (Fin.cons a v)) =
    F.rate a • pull F.point n (symbol K v) - raise K (F.point a) n (F.interior n (symbol K v)) := by
  rw [pull_symbol,interior_cons]

theorem retract (a : A) (v : Word A n) :
    up K B (n+1) (F.interior (n+1) (symbol K (Fin.cons a v))) =
      wedge K (F.rate a) n (pull F.point n (symbol K v)) + wedge K (F.point a) n (up K B n (F.interior n (symbol K v))) := by
  have hz : d K B n (pull F.point n (symbol K v)) = 0 := by rw [pull_symbol,d_symbol]
  change d K B n (F.interior (n+1) (symbol K (Fin.cons a v))) = _
  rw [contract_word,map_sub,leibniz,hz,smul_zero,zero_add,d_raise,sub_neg_eq_add]

def cartan (n : ℕ) : Omega K A n →+ Omega K B n :=
  (up K B n).comp (F.interior n) + (show Omega K A n →+ Omega K B n from (F.interior (n+1)).comp (d K A n))

theorem cartan_term (a : A) (v : Word A n) :
    F.cartan n (a • symbol K v) = F.rate a • pull F.point n (symbol K v) +
      F.point a • up K B n (F.interior n (symbol K v)) := by
  change up K B n _ + (show Omega K B n from F.interior (n+1) (d K A n (a • symbol K v))) = _
  rw [interior_scale,up_scale,d_term,contract_word]
  exact (by intros;abel : ∀ x y z : Omega K B n, x+y+(z-y) = z+x) _ _ _

variable (u : A →ₐ[K] C) (v : B →ₐ[K] D)
    (h : v.comp F.point = G.point.comp u) (hp : ∀ a, v (F.rate a) = G.rate (u a))

include h hp in
theorem compatible (x : Omega K A n) :
    pull v n.pred (F.interior n x) = G.interior n (pull u n x) := by
  have hh (a : A) : v (F.point a) = G.point (u a) := DFunLike.congr_fun h a
  have eqn (n : ℕ) (w : Word A n) :
      pull v n.pred (F.interior n (symbol K w)) = G.interior n (symbol K (u ∘ w)) := by
    induction n with
    | zero => rw [F.empty,G.empty,map_zero]
    | succ n ih =>
      generalize he : w 0 = a
      generalize hy : Fin.tail w = z
      have hw : w = Fin.cons a z := by rw [← he,← hy,Fin.cons_self_tail]
      rw [hw,map_cons,contract_word,contract_word]
      change pull v n _ = _
      rw [map_sub,pull_smul,pull_raise,← pull_comp,h,pull_comp,pull_symbol,ih,hh,hp]
  induction x using Homotopy.induction with
  | h a w => rw [interior_scale,pull_smul,pull_smul,interior_scale,eqn,pull_symbol,hh]
  | hadd x y hx hy => simp only [map_add,hx,hy]

variable {I : Ideal A} {J : Ideal B} (hf : I ≤ J.comap F.point)

def complete (n : ℕ) : Completed K I n →+ Completed K J n.pred := (F.preserves hf n).extend

theorem read {r : ℕ} {x : Completed K I n} {w : Omega K A n} (he : Adic.Lifts I r x w) :
    Adic.Lifts J r (F.complete hf n x) (F.interior n w) := (F.preserves hf n).lifting he

theorem scale (a : A) (x : Completed K I n) :
    F.complete hf n (a • x) = F.point a • F.complete hf n x := by
  refine Adic.ext (fun r => ?_)
  have hw := Adic.lifts I r x
  exact ⟨_,F.read hf (hw.smul a),by rw [interior_scale];exact (F.read hf hw).smul _⟩

def linear (n : ℕ) : Completed K I (n+1) →ₗ[K] Completed K J n where
  toFun := F.complete hf (n+1)
  map_add' := (F.complete hf (n+1)).map_add
  map_smul' a x := by
    simpa only [RingHom.id_apply,AlgHom.commutes,IsScalarTower.algebraMap_smul] using F.scale hf (algebraMap K A a) x

include h hp in
theorem square_commutes {L : Ideal C} {N : Ideal D} (hg : L ≤ N.comap G.point)
    (hu : I ≤ L.comap u) (hv : J ≤ N.comap v) (x : Completed K I n) :
    transfer v hv n.pred (F.complete hf n x) = G.complete hg n (transfer u hu n x) := by
  refine Adic.ext (fun r => ?_)
  have hw := Adic.lifts I r x
  refine ⟨_,pull_lift v hv (F.read hf hw),?_⟩
  rw [compatible F G u v h hp]
  exact G.read hg (pull_lift u hu hw)

end SharpPeriods.Homotopy.Tangent


end

/-! # The failure of equivariance of a lift is a relative Cartan homotopy -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham SharpPeriods.Homotopy
open scoped Classical
namespace SharpPeriods.FormalConnection.Lift

variable {K A B : Type} [CommRing K] [Algebra ℂ K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {τ : Derivation ℂ K K} (F : Lift τ A) (G : Lift τ B) (f : A →ₐ[K] B) {n : ℕ}

def defect : Tangent K A B where
  point := f
  rate := G.rate.comp f.toLinearMap.toAddMonoidHom - f.toLinearMap.toAddMonoidHom.comp F.rate
  base c := by
    change G.rate (f (algebraMap K A c)) - f (F.rate (algebraMap K A c)) = 0
    rw [AlgHom.commutes,G.base,F.base,AlgHom.commutes,sub_self]
  product x y := by
    change G.rate (f (x*y)) - f (F.rate (x*y)) =
      f x * (G.rate (f y)-f (F.rate y)) + f y * (G.rate (f x)-f (F.rate x))
    simp only [map_mul,product,map_add]
    ring

theorem defect_point : (F.defect G f).point = f := rfl

theorem defect_rate (a : A) : (F.defect G f).rate a = G.rate (f a)-f (F.rate a) := rfl

theorem lie_word (v : Word A n) :
    G.lie n (pull f n (symbol K v)) - pull f n (F.lie n (symbol K v)) =
      up K B n ((F.defect G f).interior n (symbol K v)) := by
  induction n with
  | zero => rw [pull_symbol,lie_nil,lie_nil,map_zero,sub_zero];rfl
  | succ n ih =>
    rw [← Fin.cons_self_tail v,Tangent.retract,defect_rate,defect_point,← ih,← wedge_apply]
    simp only [pull_wedge,lie_wedge,map_add,wedge_sub,LinearMap.sub_apply,map_sub]
    abel

theorem lie_pull (x : Omega K A n) :
    G.lie n (pull f n x) - pull f n (F.lie n x) = (F.defect G f).cartan n x := by
  induction x using Homotopy.induction with
  | h a v =>
    rw [Tangent.cartan_term,defect_point,defect_rate,← lie_word]
    simp only [pull_smul,lie_scale,map_add,smul_sub,sub_smul]
    abel
  | hadd x y hx hy => simp only [map_add,← hx,← hy];abel

def Preserves := ∀ a, G.rate (f a) = f (F.rate a)

theorem lie_natural (h : F.Preserves G f) (x : Omega K A n) :
    G.lie n (pull f n x) = pull f n (F.lie n x) := by
  have he (n : ℕ) (v : Word A n) : G.lie n (pull f n (symbol K v)) = pull f n (F.lie n (symbol K v)) := by
    induction n with
    | zero => rw [pull_symbol,lie_nil,lie_nil,map_zero]
    | succ n ih =>
      rw [← Fin.cons_self_tail v,← wedge_apply,pull_wedge,lie_wedge,lie_wedge,map_add,pull_wedge,pull_wedge,h,ih]
  induction x using Homotopy.induction with
  | h a v => rw [pull_smul,lie_scale,lie_scale,map_add,pull_smul,pull_smul,h,he]
  | hadd x y hx hy => simp only [map_add,hx,hy]

variable {I : Ideal A} {J : Ideal B} (hf : I ≤ J.comap f) (x : Completed K I n)

theorem natural (h : F.Preserves G f) :
    G.complete J n (transfer f hf n x) = transfer f hf n (F.complete I n x) := by
  refine Adic.ext (fun r => ?_)
  have he := Adic.lifts I (r+1) x
  exact ⟨_,G.read (pull_lift f hf he),by rw [lie_natural _ _ _ h];exact pull_lift f hf (F.read he)⟩

theorem homotopy :
    G.complete J n (transfer f hf n x) - transfer f hf n (F.complete I n x) =
      next K J n ((F.defect G f).complete hf n x) +
        (show Completed K J n from (F.defect G f).complete hf (n+1) (differentiate K I n x)) := by
  refine Adic.ext (fun r => ?_)
  have h := Adic.lifts I (r+1) x
  refine ⟨_,(G.read (pull_lift f hf h)).sub (pull_lift f hf (F.read h)),?_⟩
  rw [lie_pull]
  exact (next_lifts ((F.defect G f).read hf h)).add ((F.defect G f).read hf (d_lift h))

end SharpPeriods.FormalConnection.Lift
