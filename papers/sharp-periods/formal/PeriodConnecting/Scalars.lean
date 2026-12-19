module

public import PeriodFormalConnection.Adic
public import PeriodBaseChange.Adic
public import PeriodFormalSmooth.TransferSurj

@[expose] public section

/-! # Equivariant changes of scalars commute with Lie derivatives of forms -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham SharpPeriods.FormalConnection
open scoped Classical
namespace SharpPeriods.RelativeBase.Lift

variable {K L A B : Type} [CommRing K] [CommRing L] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra L B] {u : K →+* L} (f : RelativeBase.Lift u A B) {n : ℕ}

theorem wedge_map (a : A) (x : Omega K A n) :
    f.pull (n+1) (wedge K a n x) = wedge L (f.map a) n (f.pull n x) := by
  have he (v : Word A n) : f.map ∘ Fin.cons a v = Fin.cons (f.map a) (f.map ∘ v) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  induction x using Homotopy.induction with
  | h b v => simp only [map_smul,wedge_apply,pull_smul,pull_symbol,he]
  | hadd x y hx hy => simp only [map_add,hx,hy]

variable [Algebra ℂ K] [Algebra ℂ L] {τ : Derivation ℂ K K} {σ : Derivation ℂ L L}
    (F : FormalConnection.Lift τ A) (G : FormalConnection.Lift σ B)
    (h : ∀ a, G.rate (f.map a) = f.map (F.rate a))

open FormalConnection.Lift

include h in
theorem lie_map (x : Omega K A n) : G.lie n (f.pull n x) = f.pull n (F.lie n x) := by
  have he (n : ℕ) (v : Word A n) : G.lie n (f.pull n (symbol K v)) = f.pull n (F.lie n (symbol K v)) := by
    induction n with
    | zero => rw [pull_symbol,lie_nil,lie_nil,map_zero]
    | succ n ih =>
      rw [← Fin.cons_self_tail v,← wedge_apply,wedge_map,lie_wedge,lie_wedge,map_add,wedge_map,wedge_map,h,ih]
  induction x using Homotopy.induction with
  | h a v => rw [pull_smul,lie_scale,lie_scale,map_add,pull_smul,pull_smul,h,he]
  | hadd x y hx hy => simp only [map_add,hx,hy]

include h in
theorem complete_map {I : Ideal A} {J : Ideal B} (hf : I ≤ J.comap f.map) (x : Completed K I n) :
    G.complete J n (f.forward hf n x) = f.forward hf n (F.complete I n x) := by
  refine Adic.ext (fun r => ?_)
  have he := Adic.lifts I (r+1) x
  exact ⟨_,G.read (f.lifts hf he),by rw [f.lie_map F G h];exact f.lifts hf (F.read he)⟩

end SharpPeriods.RelativeBase.Lift


end

/-! # Surjective changes of ambient algebra are surjective on completed forms -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.RelativeBase.Lift

variable {K L A B : Type} [CommRing K] [CommRing L] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra L B] {u : K →+* L} (f : Lift u A B)
    (hf : Function.Surjective f.map) (J : Ideal B) (n : ℕ)

include hf in
theorem onto : Function.Surjective (f.pull n) := by
  intro x
  obtain ⟨w,rfl⟩ := symbol_surj L x
  let g := Function.surjInv hf
  have he (b : B) : f.map (g b) = b := Function.rightInverse_surjInv hf b
  refine ⟨∑ i ∈ w.support, g (w i) • symbol K (g ∘ i),?_⟩
  rw [project_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pull_smul,he,pull_symbol,show f.map ∘ (g ∘ i) = i from funext (fun j => he (i j))]

include hf in
theorem powers (r : ℕ) (y : Omega L B n) (hy : y ∈ Adic.power J _ r) :
    ∃ x ∈ Adic.power (J.comap f.map) _ r, f.pull n x = y := by
  refine Submodule.smul_induction_on hy (fun b hb w _ => ?_) (fun u v hu hv => ?_)
  · have hm : ((J.comap f.map)^r).map f.map = J^r := by rw [Ideal.map_pow,Ideal.map_comap_of_surjective f.map hf]
    obtain ⟨a,ha,he⟩ := (Ideal.mem_map_iff_of_surjective f.map hf).mp (hm.symm ▸ hb)
    obtain ⟨x,hx⟩ := onto f hf n w
    exact ⟨a • x,Submodule.smul_mem_smul ha Submodule.mem_top,by rw [pull_smul,he,hx]⟩
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact ⟨a+b,Submodule.add_mem _ ha hb,map_add _ _ _⟩

include hf in
theorem surjective {I : Ideal A} (h : I ≤ J.comap f.map) (he : I = J.comap f.map) :
    Function.Surjective (f.forward h n) := by
  subst I
  exact (f.respects h n).surjective (onto f hf n) (powers f hf J n)

end SharpPeriods.RelativeBase.Lift
