module

public import PeriodDeligne.Filtration

@[expose] public section

/-! # Strictness and lifts of associated-graded cycles -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDegeneration
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne
variable {C : System} {P : Grade C} (F : Filtration P)
/-- A cycle of total degree k on the p-th associated graded
complex, written as a representative before quotienting. -/
structure Closed (k : ℕ) (p : ℤ) (x : C.E) : Prop where
  degree : P.part k x = x
  step : x ∈ F.sub p
  next : C.d x ∈ F.sub (p+1)

/-- Lifting these cycles expresses degeneration at the first page. -/
def Lifts := ∀ k p x, Closed F k p x → ∃ y : C.Z,
  P.part k y.val = y.val ∧ x-y.val ∈ F.sub (p+1)

theorem lifts (h : F.Strict) : Lifts F := by
  intro k p x hx
  obtain ⟨y,hy,e⟩ := h (p+1) k x hx.degree hx.next
  have he : C.d (P.part k y) = C.d x := by rw [P.succ,e,←P.succ,hx.degree]
  let w : C.Z := ⟨x-P.part k y, by change C.d _ = 0; rw [map_sub,he,sub_self]⟩
  refine ⟨w,?_,?_⟩
  · change P.part k (x-P.part k y) = _
    rw [map_sub,hx.degree,P.idem]
  change x-(x-P.part k y) ∈ _
  rw [sub_sub_self]
  exact F.part k (p+1) hy

theorem shift (h : Lifts F) (k : ℕ) {p : ℤ} {x : C.E} (he : P.part k x = x) (hx : x ∈ F.sub p)
    (r : ℕ) (hd : C.d x ∈ F.sub (p+r)) :
    ∃ y : C.E, P.part k y = y ∧ y ∈ F.sub (p+r) ∧ C.d y = C.d x := by
  induction r with
  | zero => exact ⟨x,he,by simpa using hx,rfl⟩
  | succ r ih =>
    obtain ⟨y,hy,hg,hh⟩ := ih (F.down (by omega) hd)
    have e : p+(↑(r+1):ℤ) = (p+r)+1 := by omega
    rw [e] at hd ⊢
    obtain ⟨w,hw,hv⟩ := h k (p+r) y ⟨hy,hg,by rw [hh]; exact hd⟩
    exact ⟨y-w.val,by rw [map_sub,hy,hw],hv,by rw [map_sub,show C.d w.val=0 from w.prop,sub_zero,hh]⟩

theorem strict (h : Lifts F) (start : ∀ k x, P.part k x = x → ∃ a, x ∈ F.sub a) : F.Strict := by
  intro j k x he hd
  obtain ⟨a,ha⟩ := start k x he
  by_cases hj : j ≤ a
  · exact ⟨x,F.down hj ha,rfl⟩
  have e : a + ((j-a).toNat:ℤ) = j := by omega
  obtain ⟨y,_,hy,hz⟩ := shift F h k he ha (j-a).toNat (by rw [e]; exact hd)
  exact ⟨y,by rw [e] at hy; exact hy,hz⟩

/-- Vanishing of one cohomology group of the associated graded.
The cochain y can always be projected to degree k-1. -/
def Exact (k : ℕ) (p : ℤ) :=
  ∀ x, Closed F k p x → ∃ y ∈ F.sub p, x-C.d y ∈ F.sub (p+1)

theorem equal_steps {k p} (h : Exact F k p) : F.on k p = F.on k (p+1) := by
  refine le_antisymm (fun v hv => ?_) (F.mono k (by omega))
  obtain ⟨x,hx,hg,he⟩ := (F.mem k p v).mp hv
  obtain ⟨y,_,hy⟩ := h x.val ⟨hx,hg,by rw [show C.d x.val=0 from x.prop]; exact Submodule.zero_mem _⟩
  let z : C.Z := ⟨x.val-C.d y, by change C.d _ = 0; rw [map_sub,C.square,sub_zero]; exact x.prop⟩
  have e : C.cls x = C.cls z := (C.equality _ _).mpr ⟨y,(sub_sub_self ..).symm⟩
  exact ⟨z,hy,(congrArg (P.at' k) (e.symm.trans he)).trans (P.fixes k v)⟩

theorem constant {k a b} (h : a ≤ b) (g : ∀ p, a ≤ p → p < b → Exact F k p) :
    F.on k a = F.on k b := by
  suffices ∀ n : ℕ, a+n ≤ b → F.on k a = F.on k (a+n) by
    have e : a + ((b-a).toNat : ℤ) = b := by omega
    simpa only [e] using this (b-a).toNat (by omega)
  intro n; induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    rw [show a+((n+1:ℕ):ℤ) = (a+n)+1 by omega]
    exact (ih (by omega)).trans (equal_steps F (g (a+n) (by omega) (by omega)))

/-- A finite number of exact rows removes the lowest form
components of a cycle without lowering its starting degree. -/
theorem push {k p} (r : ℕ) (v : C.Z) (hv : P.part (k+1) v.val = v.val)
    (hp : v.val ∈ F.sub p) (h : ∀ q, p ≤ q → q < p+r → Exact F (k+1) q) :
    ∃ y ∈ F.sub p, P.part k y = y ∧ v.val-C.d y ∈ F.sub (p+r) := by
  induction r with
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _,by simpa using hp⟩
  | succ r ih =>
    obtain ⟨u,hu,hg,hw⟩ := ih fun q hq h' => h q hq (by omega)
    let w := v.val-C.d u
    have e : P.part (k+1) w = w := by rw [show w = v.val-C.d u from rfl,map_sub,hv,←P.succ,hg]
    have d : C.d w = 0 := by rw [show w = v.val-C.d u from rfl,map_sub,C.square,sub_zero]; exact v.prop
    obtain ⟨y,hy,hx⟩ := h (p+r) (by omega) (by omega) w ⟨e,hw,by rw [d]; exact Submodule.zero_mem _⟩
    refine ⟨u+P.part k y,(F.sub p).add_mem hu (F.part k p (F.down (by omega) hy)),
      by rw [map_add,hg,P.idem],?_⟩
    rw [map_add,sub_add_eq_sub_sub,show p+((r+1:ℕ):ℤ) = p+r+1 by omega]
    change w - C.d (P.part k y) ∈ _
    rw [P.succ,← e,←map_sub]
    exact F.part _ _ hx

theorem lift_exact {k p x} (e : Closed F k p x) (h : Exact F k p) :
    ∃ y : C.Z, P.part k y.val = y.val ∧ x-y.val ∈ F.sub (p+1) := by
  obtain ⟨u,_,hu⟩ := h _ e
  let w : C.Z := ⟨C.d u,C.square _⟩
  refine ⟨P.z k w,P.idem _ _,?_⟩
  change x - P.part k (C.d u) ∈ _
  rw [←e.degree,←map_sub]
  exact F.part _ _ hu

/-- If an outgoing group in total degree k+1 vanishes at every
higher step, the leading cocycle survives. -/
theorem lift_out {k p x} (e : Closed F k p x)
    (bound : ∃ b, ∀ v ∈ F.sub b,P.part (k+1) v = 0)
    (h : ∀ q, p < q → Exact F (k+1) q) :
    ∃ y : C.Z, P.part k y.val = y.val ∧ x-y.val ∈ F.sub (p+1) := by
  obtain ⟨b,hb⟩ := bound
  let v : C.Z := ⟨C.d x,C.square x⟩
  have hv : P.part (k+1) v.val = v.val := (P.succ _ _).symm.trans (congrArg C.d e.degree)
  obtain ⟨u,hu,hg,hw⟩ := push F (b-(p+1)).toNat v hv e.next (fun q hq _ => h q (by omega))
  have he : P.part (k+1) (v.val-C.d u) = 0 := hb _ (F.down (by omega) hw)
  rw [map_sub,hv,←P.succ,hg] at he
  let w : C.Z := ⟨x-u,(map_sub C.d _ _).trans he⟩
  exact ⟨w,by change P.part k (x-u) = x-u; rw [map_sub,e.degree,hg],
    by change x-(x-u) ∈ _; rw [sub_sub_self]; exact hu⟩

/-- Vanishing outside H^p(Ω^p), in associated-graded terms. -/
def Diagonal := ∀ (k : ℕ) (p : ℤ), 2*p ≠ k → Exact F k p

theorem diagonal_lifts (h : Diagonal F) (bound : ∀ k, ∃ b, ∀ v ∈ F.sub b,P.part k v = 0) :
    Lifts F := by
  intro k p x e
  by_cases a : 2*p = k
  · exact lift_out F e (bound _) (fun q hq => h _ _ (by omega))
  exact lift_exact F e (h k p a)

theorem diagonal_shape (h : Diagonal F) {k : ℕ} (hb : F.Bounded k) (p : ℤ) :
    F.on k p = if 2*p ≤ k then ⊤ else ⊥ := by
  obtain ⟨⟨a,ha⟩,⟨b,he⟩⟩ := hb
  split
  · by_cases hp : p ≤ a
    · exact top_unique (ha ▸ F.mono k hp)
    exact (constant F (by omega : a ≤ p) (fun q _ hq => h _ _ (by omega))).symm.trans ha
  by_cases hp : b ≤ p
  · exact bot_unique (he ▸ F.mono k hp)
  exact (constant F (by omega : p ≤ b) (fun q hq _ => h _ _ (by omega))).trans he

theorem odd (h : Diagonal F) {m : ℕ} (hb : F.Bounded (2*m+1)) : Subsingleton (P.H (2*m+1)) := by
  have he := equal_steps F (h (2*m+1) m (by omega))
  rw [diagonal_shape F h hb,diagonal_shape F h hb,ite_eq_left (by omega),ite_eq_right (by omega)] at he
  have e (v : P.H (2*m+1)) : v = 0 := by
    have hv : v ∈ (⊤ : Submodule ℂ (P.H (2*m+1))) := trivial
    rw [he] at hv
    exact hv
  exact ⟨fun x y => (e x).trans (e y).symm⟩

end SharpPeriods.PureDegeneration
