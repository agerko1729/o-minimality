module

public import PeriodEmbeddings.Intrinsic

public import PeriodVariation.Direction
public import PeriodBaseChange.Sample
public import PeriodEmbeddings.CohomologyMap
public import PeriodBaseChange.Restrictions

@[expose] public section

/-! # Exterior multiplication on completed modules at tangent vectors -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.FormalConnection
open scoped Classical
namespace SharpPeriods.Variation

variable {K A B E : Type} [CommRing K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing E]
    {I : Ideal A} {J : Ideal B} {n : ℕ} (a : A) (x : Completed K I n)

theorem completed_leibniz :
    differentiate K I n (a • x) = a • differentiate K I n x + insertD K I a n x := by
  refine Adic.ext (fun r => ?_)
  have h := Adic.lifts I (r+1) x
  refine ⟨_,d_lift (h.smul a),?_⟩
  rw [leibniz]
  exact ((d_lift h).smul a).add (insert_reads a (h.lower (Nat.le_succ _)))

theorem insert_transfer (f : A →ₐ[K] B) (h : I ≤ J.comap f) :
    transfer f h (n+1) (insertD K I a n x) = insertD K J (f a) n (transfer f h n x) := by
  refine Adic.ext (fun r => ?_)
  have e := Adic.lifts I r x
  refine ⟨_,pull_lift f h (insert_reads a e),?_⟩
  rw [Homotopy.pull_wedge]
  exact insert_reads (f a) (pull_lift f h e)

theorem evaluate_scale (S : Sample K A E (n+1)) (hs : S.Along I) (b : A) (c : E)
    (he : S.tangent a = c • S.tangent b) :
    S.evaluate hs (insertD K I a n x) = c * S.evaluate hs (insertD K I b n x) := by
  have hv := Adic.lifts I 1 x
  rw [S.compute hs le_rfl (insert_reads _ hv),S.compute hs le_rfl (insert_reads _ hv)]
  exact front_scale S b he _

theorem evaluate_twist (S : Sample K A E n) (hs : S.Along I) (l : ℕ) :
    S.evaluate hs (((-1 : K)^l) • x) = (-1 : E)^l * S.evaluate hs x := by
  rw [← IsScalarTower.algebraMap_smul A,S.scale]
  simp only [map_pow,map_neg,map_one]

end SharpPeriods.Variation


end

/-! # Multiplying cochains by compatible functions -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.DeRham SharpPeriods.FormalConnection
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.Variation

variable {K : Type} [CommRing K] [Algebra ℂ K] {m : ℕ} (A : Covering m K)

structure Section where
  a : ∀ i, A.ring i
  map : ∀ i j h, A.restrict i j h (a i) = a j

namespace Section

variable {A} (s : Section A) (u : A.cochains.Cochain) (i j : (shape m).Node) (n : ℕ)

def prod : A.cochains.Cochain := fun _ i => s.a i • u _ i

def exterior : A.cochains.Cochain
  | 0, _ => 0
  | d+1, a => twist K a • insertD K (A.ideal a) (s.a a) d (u d a)

theorem map_edge (e : (shape m).Edge i j) :
    A.cochains.forward n i j e (s.prod u n i) = s.a j • A.cochains.forward n i j e (u n i) := by
  rw [prod,forward,transfer_scale,show A.cochains.map i j e (s.a i) = s.a j from s.map i j _]

theorem horizontal : A.cochains.horizontal n j (s.prod u) = s.a j • A.cochains.horizontal n j u := by
  unfold Hartshorne.Algebras.horizontal
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  rw [s.map_edge u i j n e]
  exact smul_comm ..

theorem vertical : A.cochains.sign i • A.cochains.vertical i (s.prod u) n =
    s.a i • (A.cochains.sign i • A.cochains.vertical i u n) + s.exterior u n i := by
  cases n with
  | zero => simp [Hartshorne.Algebras.vertical,exterior]
  | succ n =>
    rw [Hartshorne.Algebras.vertical,prod,completed_leibniz,smul_add,smul_comm (A.cochains.sign i)]
    rw [exterior,Hartshorne.Algebras.vertical,sign_eq,IsScalarTower.algebraMap_smul,IsScalarTower.algebraMap_smul]

theorem product_rule : A.cochains.D (s.prod u) = s.prod (A.cochains.D u) + s.exterior u := by
  rw [D_eq,D_eq]
  funext n i
  rw [diff,horizontal,vertical]
  change _ = s.a i • (A.cochains.sign i • A.cochains.vertical i u n + A.cochains.horizontal n i u) + _
  rw [smul_add,add_right_comm]

end Section
end SharpPeriods.Variation


end

/-! # Adjoining formal variables for scalar coefficient functions -/

noncomputable section
set_option autoImplicit false
open Function SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open scoped Classical
namespace SharpPeriods.Variation

variable {m : ℕ} (A : Covering m ℂ) (κ : Type) (i j : Index m)

abbrev Polynomial := MvPolynomial κ (A.ring i)

def coefficients : A.ring i →ₐ[ℂ] Polynomial A κ i := IsScalarTower.toAlgHom _ _ _

def transition (h : Le i j) : Polynomial A κ i →ₐ[ℂ] Polynomial A κ j :=
  MvPolynomial.mapAlgHom (A.restrict i j h)

theorem transition_C (h : Le i j) (b : A.ring i) :
    transition A κ i j h (MvPolynomial.C b) = MvPolynomial.C (A.restrict i j h b) :=
  MvPolynomial.map_C _ _

theorem transition_X (h : Le i j) (b : κ) :
    transition A κ i j h (MvPolynomial.X b) = MvPolynomial.X b := MvPolynomial.map_X _ _

theorem transition_comp (l : Index m) (h : Le i j) (e : Le j l) :
    (transition A κ j l e).comp (transition A κ i j h) = transition A κ i l (le_trans h e) := by
  refine AlgHom.ext (fun x => ?_)
  induction x using MvPolynomial.induction_on with
  | C c =>
    simp only [AlgHom.comp_apply,transition_C]
    exact congrArg MvPolynomial.C (DFunLike.congr_fun (A.comp i j l h e) c)
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul_X x b hx =>
    rw [map_mul,map_mul,hx]
    simp only [AlgHom.comp_apply,transition_X]

theorem transition_id : transition A κ i i le_rfl = AlgHom.id _ _ := by
  refine AlgHom.ext (fun x => ?_)
  induction x using MvPolynomial.induction_on with
  | C c => rw [transition_C,A.id,AlgHom.id_apply,AlgHom.id_apply]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul_X x b hx => rw [map_mul,map_mul,hx,transition_X];rfl

theorem transition_coeff (h : Le i j) :
    (transition A κ i j h).comp (coefficients A κ i) = (coefficients A κ j).comp (A.restrict i j h) :=
  AlgHom.ext (transition_C A κ i j h)

abbrev extended : Covering m ℂ where
  ring i := Polynomial A κ i
  ideal i := (A.ideal i).map (coefficients A κ i)
  restrict := transition A κ
  id := transition_id A κ
  comp := transition_comp A κ
  along i j h := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    change ((transition A κ i j h).comp (coefficients A κ i)) b ∈ (A.ideal j).map (coefficients A κ j)
    rw [transition_coeff]
    exact Ideal.mem_map_of_mem _ (A.along i j h hb)

def embedding : Hom A (extended A κ) where
  map := coefficients A κ
  comm := transition_coeff A κ
  along _ := Ideal.le_comap_map

end SharpPeriods.Variation


end

/-! # Specializing the supplementary coordinates to scalar weights -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.DeRham
open scoped Classical
namespace SharpPeriods.Variation

variable {m : ℕ} (A : Covering m ℂ) {κ : Type} (w : κ → ℂ) (i j : Index m)

def variableAt (a : κ) : Section (extended A κ) :=
  ⟨fun _ => MvPolynomial.X a,fun p q h => transition_X A κ p q h a⟩

def valueAt : Polynomial A κ i →ₐ[ℂ] A.ring i :=
  (MvPolynomial.aeval (fun a => algebraMap ℂ (A.ring i) (w a))).restrictScalars ℂ

theorem at_C (b : A.ring i) : valueAt A w i (MvPolynomial.C b) = b := MvPolynomial.aeval_C _ _

theorem at_X (b : κ) : valueAt A w i (MvPolynomial.X b) = algebraMap ℂ (A.ring i) (w b) :=
  MvPolynomial.aeval_X _ _

theorem at_comp (h : Le i j) :
    (A.restrict i j h).comp (valueAt A w i) = (valueAt A w j).comp (transition A κ i j h) := by
  refine AlgHom.ext (fun x => ?_)
  induction x using MvPolynomial.induction_on with
  | C c => simp only [AlgHom.comp_apply,transition_C,at_C]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul_X x b hx =>
    rw [map_mul,map_mul,hx]
    simp only [AlgHom.comp_apply,transition_X,at_X,AlgHom.commutes]

def specialize : Hom (extended A κ) A where
  map := valueAt A w
  comm := at_comp A w
  along i := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    change valueAt A w i (MvPolynomial.C x) ∈ A.ideal i
    rwa [at_C]

theorem specializes : (specialize A w).comp (embedding A κ) = Hom.id A :=
  Hom.ext (funext fun i => AlgHom.ext (at_C A w i))

theorem weight_prod (a : κ) (u : (extended A κ).cochains.Cochain) :
    (specialize A w).total ((variableAt A a).prod u) = w a • (specialize A w).total u := by
  funext n i
  have he := transfer_scale ((specialize A w).map i) ((specialize A w).along i) (u n i) ((variableAt A a).a i)
  rw [show (specialize A w).map i ((variableAt A a).a i) = algebraMap ℂ (A.ring i) (w a) from at_X A w i a,
    IsScalarTower.algebraMap_smul] at he
  exact he

variable [Fintype κ] (y : κ → A.cochains.Cochain)

def weighted := ∑ j,(variableAt A j).prod ((embedding A κ).total (y j))

theorem weighted_value :
    (specialize A w).total (weighted A y) = ∑ j,w j • y j := by
  simp only [weighted,map_sum,weight_prod,← Hom.total_comp,specializes,Hom.total_id]

end SharpPeriods.Variation


end

/-! # Differential and evaluation of a weighted absolute cochain -/

noncomputable section
set_option autoImplicit false
open SharpPeriods.Cech SharpPeriods.AlgebraicPairs SharpPeriods.Embeddings
open SharpPeriods.DeRham SharpPeriods.FormalConnection SharpPeriods.Hartshorne.Algebras
open scoped Classical
namespace SharpPeriods.Variation

variable {m : ℕ} (A : Covering m ℂ) {κ : Type} [Fintype κ] (y : κ → A.cochains.Cochain)

theorem weighted_D : (extended A κ).cochains.D (weighted A y) =
    ∑ j,((variableAt A j).prod ((embedding A κ).total (A.cochains.D (y j))) +
      (variableAt A j).exterior ((embedding A κ).total (y j))) := by
  simp only [weighted,map_sum,Section.product_rule,Hom.total_D]

variable (i : (shape m).Node) {n : ℕ} (S : Sample ℂ ((extended A κ).ring i) ℂ n)
    (hs : S.Along ((extended A κ).ideal i))

abbrev restrictSample := S.comp ((embedding A κ).map i)
abbrev restrictAlong := S.along_comp ((embedding A κ).map i) ((embedding A κ).along i) hs

theorem weighted_read :
    S.evaluate hs ((extended A κ).cochains.D (weighted A y) n i) =
      ∑ j,(S.point (MvPolynomial.X j) * (restrictSample A i S).evaluate (restrictAlong A i S hs)
          (A.cochains.D (y j) n i) + S.evaluate hs ((variableAt A j).exterior ((embedding A κ).total (y j)) n i)) := by
  rw [weighted_D]
  simp only [Finset.sum_apply,Pi.add_apply,map_sum,map_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Section.prod,Sample.scale]
  have he := S.on_transfer ((embedding A κ).map i) ((embedding A κ).along i) hs (A.cochains.D (y j) n i)
  exact congrArg (fun c => S.point (MvPolynomial.X j) * c + _) he

variable (T : Sample ℂ ((extended A κ).ring i) ℂ (n+1)) (ht : T.Along ((extended A κ).ideal i))

omit [Fintype κ] in
theorem weight_exterior (a : κ) (t : A.ring i) (c : ℂ)
    (he : T.tangent (MvPolynomial.X a) = c • T.tangent (MvPolynomial.C t)) :
    T.evaluate ht ((variableAt A a).exterior ((embedding A κ).total (y a)) (n+1) i) =
      twist ℂ i * (c * (restrictSample A i T).evaluate (restrictAlong A i T ht)
        (insertD ℂ (A.ideal i) t n (y a n i))) := by
  change T.evaluate ht (((-1:ℂ)^((shape m).level i)) • insertD ℂ _ (MvPolynomial.X a) n
    (transfer ((embedding A κ).map i) ((embedding A κ).along i) n (y a n i))) = _
  rw [evaluate_twist,evaluate_scale _ _ _ _ _ _ he]
  have h := insert_transfer t (y a n i) ((embedding A κ).map i) ((embedding A κ).along i)
  rw [show (embedding A κ).map i t = MvPolynomial.C t from rfl] at h
  rw [← h,Sample.on_transfer]
  rfl

end SharpPeriods.Variation
