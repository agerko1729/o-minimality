module

public import PeriodDeligne.Flags

@[expose] public section

/-! # Induced filtrations in the image of a weight step -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
namespace Flags

variable {A B C : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] (X : Flags A) (Y : Flags B) (Z : Flags C)
  (a : A →ₗ[ℂ] B) (i : B →ₗ[ℂ] C) (W : ℕ → Submodule ℂ B) (b : ℤ) (l : ℕ)

/-- The connecting homomorphism into the preceding weight step. -/
structure Left : Prop where
  pure : X.Pure (b+l-1)
  mixed : Y.Mixed W b l
  maps : X.Maps Y a
  inc : Y.Maps Z i
  strict : Y.Strict Z i
  eqn : i.ker = a.range

variable {X Y Z a i W b l} (h : Left X Y Z a i W b l)
include h

theorem Left.zero (x : A) : i (a x) = 0 := by
  change a x ∈ i.ker
  rw [h.eqn]; exact ⟨x,rfl⟩

theorem Left.low {j : ℕ} (hj : j < l) {x : B} (hx : x ∈ W j) (he : i x = 0) : x = 0 :=
  Submodule.disjoint_def.mp ((top_weight h.pure h.mixed h.maps).2 j hj) x hx
    (h.eqn ▸ (show x ∈ i.ker from he))

theorem Left.reflect {j : ℕ} (hj : j < l) {x : B} (hx : x ∈ W j)
    {s : Bool} {p : ℤ} (hf : i x ∈ Z.flag s p) : x ∈ Y.flag s p := by
  obtain ⟨y,hy,ey⟩ := h.strict s p x hf
  have ha : x-y ∈ a.range := by
    rw [← h.eqn,LinearMap.mem_ker,map_sub,ey,sub_self]
  obtain ⟨v,hv⟩ := ha
  obtain ⟨u,hu,t,ht,rfl⟩ := h.pure.split s p v
  have ex : (y + a u) + a t = x := by
    rw [add_assoc,← map_add,hv]; abel
  have hm := h.mixed.mono (show j≤l-1 by omega) (by omega) hx
  have ht' : a t ∈ Y.flag (!s) (b+((l-1:ℕ):ℤ)+1-p) := by
    rw [show b+((l-1:ℕ):ℤ)+1-p = b+l-1+1-p by omega]
    exact h.maps _ _ ht
  have hu' := (Y.flag s p).add_mem hy (h.maps _ _ hu)
  have full : W (l-1+1) = ⊤ := by rw [show l-1+1=l by omega,h.mixed.last]
  have hy' := h.mixed.disjoint (l-1) (by omega) s p (y+a u)
    ⟨hu',by rw [full]; exact Submodule.mem_top⟩ (a t)
    ⟨ht',by rw [full]; exact Submodule.mem_top⟩ (ex.symm ▸ hm)
  have hz : a t ∈ W (l-1) := by
    rw [show a t = x - (y+a u) by rw [← ex]; abel]
    exact (W _).sub_mem hm hy'
  rw [h.low (by omega) hz (h.zero t),add_zero] at ex
  exact ex ▸ hu'

theorem Left.lift {j : ℕ} (hj : j ≤ l) {s : Bool} {p : ℤ} {x : C}
    (hx : x ∈ Z.flag s p ⊓ (W j).map i) : x ∈ (Y.flag s p ⊓ W j).map i := by
  obtain ⟨hf,y,hy,rfl⟩ := hx
  rcases hj.eq_or_lt with rfl | hj
  · obtain ⟨v,hv,he⟩ := h.strict s p y hf
    exact ⟨v,⟨hv,by rw [h.mixed.last]; exact Submodule.mem_top⟩,he⟩
  exact ⟨y,⟨h.reflect hj hy hf,hy⟩,rfl⟩

theorem Left.spans {j : ℕ} (hj : j < l) (s : Bool) (p : ℤ) :
    (W (j+1)).map i ≤ (Z.flag s p ⊓ (W (j+1)).map i) ⊔
      (Z.flag (!s) (b+j+1-p) ⊓ (W (j+1)).map i) ⊔ (W j).map i := by
  refine (Submodule.map_mono (h.mixed.spans j hj s p)).trans ?_
  rw [Submodule.map_sup,Submodule.map_sup]
  have ht (s : Bool) (p : ℤ) : (Y.flag s p ⊓ W (j+1)).map i ≤ Z.flag s p ⊓ (W (j+1)).map i := by
    rintro _ ⟨v,⟨hv,hw⟩,rfl⟩
    exact ⟨h.inc s p hv,⟨v,hw,rfl⟩⟩
  exact sup_le_sup (sup_le_sup (ht _ _) (ht _ _)) le_rfl

theorem Left.disjoint {j : ℕ} (hj : j < l) (s : Bool) (p : ℤ) {u v : C}
    (hu : u ∈ Z.flag s p ⊓ (W (j+1)).map i)
    (hv : v ∈ Z.flag (!s) (b+j+1-p) ⊓ (W (j+1)).map i)
    (he : u+v ∈ (W j).map i) : u ∈ (W j).map i := by
  obtain ⟨x,hx,rfl⟩ := h.lift hj hu
  obtain ⟨y,hy,rfl⟩ := h.lift hj hv
  obtain ⟨z,hz,ez⟩ := he
  have en : i (x+y-z) = 0 := by rw [map_sub,map_add,ez,sub_self]
  by_cases e : j+1 = l
  · obtain ⟨w,ew⟩ := h.eqn ▸ (show x+y-z ∈ i.ker from en)
    obtain ⟨u,hu',v,hv',rfl⟩ := h.pure.split s p w
    have ht : b+l-1+1-p = b+(j:ℤ)+1-p := by omega
    rw [ht] at hv'
    have ex : (x-a u) + (y-a v) = z := by
      rw [show x-a u+(y-a v)=x+y-a (u+v) by rw [map_add]; abel,ew]; abel
    have hi := h.mixed.disjoint j hj s p (x-a u)
      ⟨(Y.flag _ _).sub_mem hx.1 (h.maps _ _ hu'),by rw [e,h.mixed.last]; exact Submodule.mem_top⟩
      (y-a v) ⟨(Y.flag _ _).sub_mem hy.1 (h.maps _ _ hv'),
        by rw [e,h.mixed.last]; exact Submodule.mem_top⟩ (ex.symm ▸ hz)
    exact ⟨x-a u,hi,by rw [map_sub,h.zero,sub_zero]⟩
  have et := h.low (show j+1<l by omega)
    ((W _).sub_mem ((W _).add_mem hx.2 hy.2) (h.mixed.inc j hj hz)) en
  exact ⟨x,h.mixed.disjoint j hj s p x hx y hy ((sub_eq_zero.mp et).symm ▸ hz),rfl⟩

end Flags

end SharpPeriods.Deligne


end

/-! ## The kernel on the new top weight -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
namespace Flags

variable {C D E : Type} [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
  [AddCommGroup E] [Module ℂ E] (Z : Flags C) (U : Flags D) (V : Flags E)
  (r : C →ₗ[ℂ] D) (d : D →ₗ[ℂ] E) (T : ℕ → Submodule ℂ E) (b : ℤ) (l : ℕ)

/-- The connecting homomorphism out of the new weight grade. -/
structure Right : Prop where
  pure : U.Pure (b+l)
  mixed : V.Mixed T (b+1) l
  maps : U.Maps V d
  res : Z.Maps U r
  strict : Z.Strict U r
  eqn : d.ker = r.range

variable {Z U V r d T b l} (h : Right Z U V r d T b l)
include h

theorem Right.lift (s : Bool) (p : ℤ) (y : D) (hy : y ∈ U.flag s p) (he : d y = 0) :
    ∃ x ∈ Z.flag s p, r x = y := by
  obtain ⟨x,rfl⟩ := h.eqn ▸ (show y ∈ d.ker from he)
  exact h.strict s p x hy

theorem Right.spans (s : Bool) (p : ℤ) :
    ⊤ ≤ Z.flag s p ⊔ Z.flag (!s) (b+l+1-p) ⊔ r.ker := by
  intro u _
  obtain ⟨x,hx,y,hy,ez⟩ := h.pure.split s p (r u)
  have hd : d (x+y) = 0 := by
    rw [ez,← LinearMap.mem_ker,h.eqn]
    exact ⟨u,rfl⟩
  rw [map_add] at hd
  have gy : d x ∈ V.flag (!s) (b+l+1-p) := by
    rw [eq_neg_of_add_eq_zero_left hd]; exact (V.flag _ _).neg_mem (h.maps _ _ hy)
  have ex : d x = 0 := h.mixed.separates le_rfl (by omega)
    (by rw [h.mixed.last]; exact Submodule.mem_top) (h.maps s p hx) gy
  rw [ex,zero_add] at hd
  obtain ⟨a,ha,ea⟩ := h.lift s p x hx ex
  obtain ⟨b',hb,eb⟩ := h.lift (!s) _ y hy hd
  exact Submodule.mem_sup.mpr ⟨a+b',Submodule.mem_sup.mpr ⟨a,ha,b',hb,rfl⟩,u-(a+b'),
    by rw [LinearMap.mem_ker,map_sub,map_add,ea,eb,ez,sub_self], by abel⟩

theorem Right.disjoint (s : Bool) (p : ℤ) {u v : C}
    (hu : u ∈ Z.flag s p) (hv : v ∈ Z.flag (!s) (b+l+1-p)) (he : u+v ∈ r.ker) :
    u ∈ r.ker := by
  rw [LinearMap.mem_ker,map_add] at he
  apply Submodule.disjoint_def.mp (h.pure.opposed s p).disjoint (r u) (h.res _ _ hu)
  rw [eq_neg_of_add_eq_zero_left he]
  exact (U.flag _ _).neg_mem (h.res _ _ hv)

end Flags

end SharpPeriods.Deligne


end

/-! ## Deligne's induction on the length of the weight filtration -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.Deligne
namespace Flags

variable {A B C D E : Type}
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
  {X : Flags A} {Y : Flags B} {Z : Flags C} {U : Flags D} {V : Flags E}
  {a : A →ₗ[ℂ] B} {i : B →ₗ[ℂ] C} {r : C →ₗ[ℂ] D} {d : D →ₗ[ℂ] E}
  {W : ℕ → Submodule ℂ B} {W' : ℕ → Submodule ℂ C} {T : ℕ → Submodule ℂ E}
  {b : ℤ} {l : ℕ}

theorem finite_extension (hi : Y.Maps Z i) (hr : Z.Maps U r) (e : r.ker = i.range)
    (si : Y.Strict Z i) (sr : Z.Strict U r) (f : Y.Finite) (g : U.Finite) : Z.Finite := by
  intro s
  obtain ⟨⟨v,hv⟩,⟨x,hx⟩⟩ := f s
  obtain ⟨⟨w,hw⟩,⟨y,hy⟩⟩ := g s
  refine ⟨⟨min v w,top_unique ?_⟩,⟨max x y,bot_unique ?_⟩⟩
  · intro z _
    have he : r z ∈ U.flag s w := by rw [hw]; exact Submodule.mem_top
    obtain ⟨t,ht,et⟩ := sr s w z he
    have ha : z-t ∈ i.range := by rw [← e,LinearMap.mem_ker,map_sub,et,sub_self]
    obtain ⟨u,eu⟩ := ha
    have hu : u ∈ Y.flag s v := by rw [hv]; exact Submodule.mem_top
    rw [show z=i u+t by rw [eu,sub_add_cancel]]
    exact (Z.flag _ _).add_mem (Z.down s (min_le_left ..) (hi s v hu)) (Z.down s (min_le_right ..) ht)
  intro z hz
  have hm : r z ∈ U.flag s y := hr s y (Z.down s (le_max_right ..) hz)
  rw [hy] at hm
  obtain ⟨u,rfl⟩ := e ▸ (show z ∈ r.ker from hm)
  obtain ⟨v',hf,ef⟩ := si s x u (Z.down s (le_max_left ..) hz)
  rw [hx] at hf
  rw [← ef,show v'=0 from hf,map_zero]
  exact Submodule.zero_mem _

/-- The new graded piece has weight b+l. Its two connecting maps have equal
weights at the adjacent end of the preceding filtration. -/
theorem splice (h : Left X Y Z a i W b l) (t : Right Z U V r d T b l)
    (e : r.ker = i.range) (hw : ∀ j ≤ l, W' j = (W j).map i) (ht : W' (l+1) = ⊤) :
    Z.Mixed W' b (l+1) := by
  have ker : W' l = r.ker := by rw [hw l le_rfl,h.mixed.last,Submodule.map_top,e]
  refine ⟨finite_extension h.inc t.res e h.strict t.strict h.mixed.finite t.pure.finite,
    by rw [hw 0 (Nat.zero_le _),h.mixed.first,Submodule.map_bot],ht,?_,?_,?_⟩
  · intro j hj
    by_cases eq : j=l
    · rw [eq,ht]; exact le_top
    rw [hw j (by omega),hw (j+1) (by omega)]
    exact Submodule.map_mono (h.mixed.inc j (by omega))
  · intro j hj s p
    by_cases eq : j=l
    · rw [eq,ker,ht,inf_top_eq,inf_top_eq]; exact t.spans s p
    rw [hw j (by omega),hw (j+1) (by omega)]
    exact h.spans (by omega) s p
  intro j hj s p
  by_cases eq : j=l
  · rw [eq,ker,ht,inf_top_eq,inf_top_eq]
    exact fun _ hx _ hy he => t.disjoint s p hx hy he
  rw [hw j (by omega),hw (j+1) (by omega)]
  exact fun _ hx _ hy he => h.disjoint (by omega) s p hx hy he

end Flags

end SharpPeriods.Deligne
