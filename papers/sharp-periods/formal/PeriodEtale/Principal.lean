module

public import PeriodEtale.Cut
public import PeriodDescent.Open

@[expose] public section

/-!
# Recovering the full horizontal vector on a principal simplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Etale

open scoped BigOperators

open Set Filter SharpLN.LN Boxes AlgebraicChart Descent Volumes Cycles Stokes.Description Matrix MvPolynomial

open scoped Topology
variable {n a k r : ℕ} {A : Affine n a} {Y : LocalCoeffs n a r} {P : CPoly n}

def identity (n r : ℕ) (i j : Fin r) : Fraction n := ⟨C ((1 : Matrix (Fin r) (Fin r) ℂ) i j),1⟩

theorem values_identity (x : Space n) : values (identity n r) x = 1 := by
  ext i j
  simp only [values,identity,Fraction.value,eval_C,map_one,div_one]

def duplicate (S : Set (RealSpace (Descent.size k n a))) : Set (RealSpace (Descent.size (Descent.size k n a) n a)) :=
  {x | initial x ∈ S ∧ suffix x = suffix (initial x : RealSpace (Descent.size k n a))}

theorem duplicate_image (S : Set (RealSpace (Descent.size k n a))) : initial '' duplicate S = S := by
  refine Subset.antisymm (fun _ ⟨x,hx,he⟩ => he ▸ hx.1) ?_
  intro x hx
  refine ⟨Fin.append x (suffix x),?_,initial_append _ _⟩
  simp only [duplicate,mem_ofPred_eq,initial_append,suffix_append,hx,and_self]

theorem duplicate_join {S : Set (RealSpace (Descent.size k n a))} {x} (hx : x ∈ duplicate S) :
    Grid.join x = Grid.join (initial x : RealSpace (Descent.size k n a)) := by
  rw [show x = Fin.append (initial x) (Grid.split (Grid.join (initial x : RealSpace (Descent.size k n a))))
    by rw [split_join,← hx.2,append_split],Grid.join_split,initial_append]

theorem duplicate_test {S : Set (RealSpace (Descent.size k n a))} (h : Described (· ∈ S)) :
    Described (· ∈ duplicate S) := by
  let m := (n+a)+(n+a)
  have hc := Copy.left (k+m) m
  exact (h.pull (Tuple.copy hc)).both
    ((Tuple.copy (Copy.right (k+m) m)).eqv (Tuple.copy ((Copy.right k m).comp hc)))

theorem principal_vector {S W : Set (RealSpace (Descent.size k n a))} {w : RealSpace (Descent.size k n a) → Space r}
    (hG : GraphsOn A Y P) (hs : Described (· ∈ S)) (hi : S ⊆ W) (hg : S ⊆ good A P k)
    (hw : Germs A Y (fun x : W => Grid.join x.val) (fun x : W => w x.val)) :
    Converse.Def Leaves (Cycles.mapGraph S (Grid.split ∘ w)) := by
  have hm : MapsTo Grid.join (duplicate S) A.part := by
    intro x hx
    rw [duplicate_join hx]
    exact (hg hx.1).1
  have hd : ∀ x ∈ duplicate S, eval (A.u (Grid.join x)) P ≠ 0 := by
    intro x hx
    rw [duplicate_join hx]
    exact (hg hx.1).2
  have single : Single A Y (duplicate S) (identity (n+a) r) w := by
    intro x _
    refine ⟨w (initial x),fun y γ hγ => ?_⟩
    let g : unitInterval → W := fun t => ⟨initial (γ t),hi (hγ t).1⟩
    have hc : Continuous g :=
      ((continuous_pi (fun _ => continuous_apply _)).comp γ.continuous).subtype_mk _
    refine ⟨fun t => w (g t).val,?_,by simp only [g,Path.source],?_⟩
    · intro t
      obtain ⟨U,ho,hu,X,hX,he⟩ := hw (g t)
      refine ⟨U,ho,?_,X,hX,?_⟩
      · change Grid.join (γ t) ∈ U
        rw [duplicate_join (hγ t)]
        exact hu
      filter_upwards [hc.continuousAt.eventually he] with z hz
      exact hz.trans (congrArg X (duplicate_join (hγ z)).symm)
    · rw [values_identity,one_mulVec]
      simp only [g,Path.target]
  have hh := hG _ _ _ _ _ (duplicate_test hs) hm hd single
  simpa only [Descent.graph,duplicate_image] using hh

end SharpPeriods.Etale
