module

public import PeriodKashiwaraPrimitive.Theorem

@[expose] public section

/-!
# The length of the primitive strings bounds the monodromy filtration and operator
-/

noncomputable section

namespace SharpPeriods.PrimitiveStructure

open Function Set Module
open MixedSubobjects (System Maps ofMixed)
open DeligneGeometry (Mixed)
open scoped Classical ComplexOrder
set_option autoImplicit false
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : System V) (A B : Submodule ℂ V)
  (c : ℤ) (N : End ℂ V) (j : ℕ)


open KashiwaraPrimitive (layer below primitive Data Lefschetz)
variable {H A B c N} (a : Data H A B N) (l : Lefschetz H A B c N) {n : ℕ}
  (k : ∀ i:ℕ,n< i → primitive H A B c N i=below H A B (c+i))
include a l k
theorem upper_step {j : ℕ} (hj : n<j) : layer H B (c+j)≤below H A B (c+j) := by
  obtain ⟨x,hx⟩ := H.bounded.last
  have g (r : ℕ) (i : ℕ) (b : n< i) (q : x<c+i+r) : layer H B (c+i)≤below H A B (c+i) := by
    induction r generalizing i with
    | zero =>
      intro v hv
      have t := top_unique (hx.ge.trans (H.bounded.mono (show x≤c+i-1 by omega)))
      exact ⟨hv,Submodule.mem_sup_right (by rw [t];exact Submodule.mem_top)⟩
    | succ r h =>
      rw [← a.decomposition i l,k i b]
      refine sup_le le_rfl ?_
      rintro _ ⟨y,hy,rfl⟩
      have m := h (i+2) (by omega) (by omega)
      rw [show c+↑(i+2)=c+i+2 by omega] at m
      simpa using a.descend 1 (m hy)
  exact g (x-c+1).toNat j hj (by omega)

theorem lower_step {j : ℕ} (hj : n<j) : layer H B (c-j)≤below H A B (c-j) := by
  intro v hv
  obtain ⟨x,t,h⟩ := l.surjective j v hv
  have u := a.descend j (upper_step a l k hj t)
  rw [show c+(j:ℤ)-2*j=c-j by omega] at u
  refine ⟨hv,?_⟩
  exact (sub_sub_cancel _ v) ▸ (A⊔H.M (c-j-1)).sub_mem u.2 h

theorem reduce {z : ℤ} (t : z<c-n ∨ c+n<z) {x : V} (m : x∈layer H B z) :
    ∃ y∈layer H B (z-1),x-y∈A := by
  have i : x∈below H A B z := by
    rcases t with e|e
    · have u := lower_step a l k (show n<(c-z).toNat by omega)
      rw [show c-↑(c-z).toNat=z by omega] at u
      exact u m
    have u := upper_step a l k (show n<(z-c).toNat by omega)
    rw [show c+↑(z-c).toNat=z by omega] at u
    exact u m
  obtain ⟨w,hw,y,hy,r⟩ := Submodule.mem_sup.mp i.2
  exact ⟨y,⟨(eq_sub_of_add_eq' r).symm ▸ B.sub_mem m.1 (a.includes hw),hy⟩,
    (eq_sub_of_add_eq r) ▸ hw⟩

theorem clipped : layer H B (c-n-1)≤A ∧ B≤A⊔layer H B (c+n) := by
  have lift (p u : ℤ) (w : p≤u) (s : ∀ i:ℤ,p< i → i≤u → i<c-n ∨ c+n< i) :
      layer H B u≤A⊔layer H B p := by
    induction u using Int.inductionOn' (b:=p) with
    | zero => exact le_sup_right
    | pred b r _ => omega
    | succ b r h =>
      intro x hx
      obtain ⟨y,hy,e⟩ := reduce a l k (s _ (by omega) le_rfl) hx
      rw [add_sub_cancel_right] at hy
      exact (sub_add_cancel x y) ▸ (A⊔layer H B p).add_mem (Submodule.mem_sup_left e)
        (h r (fun i f g => s i f (by omega)) hy)
  obtain ⟨u,e⟩ := H.bounded.first
  obtain ⟨v,f⟩ := H.bounded.last
  have b := lift (min u (c-n-1)) (c-n-1) (min_le_right _ _) (by intros;omega)
  have d := lift (c+n) (max v (c+n)) (le_max_right _ _) (by intros;omega)
  have t : H.M (min u (c-n-1))=⊥ := bot_unique ((H.bounded.mono (min_le_left _ _)).trans_eq e)
  have s : H.M (max v (c+n))=⊤ := top_unique (f.ge.trans (H.bounded.mono (le_max_left _ _)))
  simpa [layer,t,s] using And.intro b d

theorem nil_index : MapsTo (N^(n+1)) B A := by
  obtain ⟨d,t⟩ := clipped a l k
  intro x hx
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp (t hx)
  rw [map_add]
  have m := a.transport (n+1) hw
  exact A.add_mem (KashiwaraGlue.stable_power a.stable _ hv)
    (d ⟨m.1,H.bounded.mono (by omega) m.2⟩)


end SharpPeriods.PrimitiveStructure
