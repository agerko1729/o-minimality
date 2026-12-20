module

public import PeriodDelignePairs

@[expose] public section

/-! # Removing and reinstating the marked vertex -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedFaces
open Cech
open DeligneLine (G)
variable {m:ℕ}

abbrev Plain (j:Index m) := (0:Vertex m)∉setAt j

def raise (j:Index m) : Index m := index (insert 0 (setAt j)) (by
  obtain ⟨a,h,t⟩ := active j
  exact ⟨a,Finset.mem_insert_of_mem h,t⟩)
def lower (j:Index m) : Index m := index ((setAt j).erase 0) (by
  obtain ⟨a,h,t⟩ := active j
  exact ⟨a,Finset.mem_erase.mpr ⟨t,h⟩,t⟩)
@[simp] theorem up (j:Index m) : setAt (raise j)=insert 0 (setAt j) := setAt_index ..
@[simp] theorem down (j:Index m) : setAt (lower j)=(setAt j).erase 0 := setAt_index ..
theorem marked (j:Index m) : ¬Plain (raise j) := by simp [Plain]
theorem plain (j:Index m) : Plain (lower j) := by simp [Plain]
theorem undo {j:Index m} (t:Plain j) : lower (raise j)=j := setAt_injective (by rw [down,up,Finset.erase_insert t])
theorem restore {j:Index m} (t:¬Plain j) : raise (lower j)=j := setAt_injective (by
  rw [up,down,Finset.insert_erase (not_not.mp t)])
theorem raised {j:Index m} (t:Plain j) : level (raise j)=level j+1 := by
  have e := level_eq (raise j)
  rw [up,Finset.card_insert_of_notMem t,←level_eq j] at e
  omega

abbrev atNode (i:G.Node) (j:Index m) := if i.val=0 then j else raise j
theorem grade (i:G.Node) {j:Index m} (t:Plain j) : level (atNode i j)=level j+G.level i := by
  fin_cases i
  · rfl
  exact raised t
theorem match' : Bijective (fun x:G.Node × {j:Index m // Plain j} => atNode x.1 x.2.val) := by
  constructor
  · rintro ⟨i,⟨j,a⟩⟩ ⟨k,⟨l,b⟩⟩ e
    fin_cases i <;> fin_cases k
    · change j=l at e;subst l;rfl
    · change j=raise l at e;exact (marked l (e ▸ a)).elim
    · change raise j=l at e;exact (marked j (e.symm ▸ b)).elim
    change raise j=raise l at e
    have c := (undo a).symm.trans ((congrArg lower e).trans (undo b))
    subst l;rfl
  intro j
  by_cases a:Plain j
  · exact ⟨(0,⟨j,a⟩),rfl⟩
  exact ⟨(1,⟨lower j,plain j⟩), restore a⟩

end SharpPeriods.DeligneMarkedFaces


end

/-! ## The horizontal differential on the marked part has the opposite sign -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedFaces
open Cech
open DeligneLine (G)
variable {m:ℕ}

abbrev Edge (i j:Index m) := (shape m).Edge i j
def make {i j:Index m} (e:Adj i j) : Edge i j := ⟨0,by simp [e]⟩
variable {i j:Index m}

def boundary (h:Plain j) : Edge j (raise j) := make ⟨0,h,up j⟩
theorem before (h:Plain j) (e:Edge i j) : Plain i := fun a => h ((adj e).subset a)
theorem upper (h:Plain j) (e:Edge i j) : Adj (raise i) (raise j) := by
  obtain ⟨u,a,b⟩ := adj e
  have t : u≠0 := fun r => h (r ▸ (b.symm ▸ Finset.mem_insert_self _ _))
  exact ⟨u,by simp [t,a],by rw [up,up,b,Finset.insert_comm]⟩
def upperEdge (h:Plain j) (e:Edge i j) := make (upper h e)
theorem opposite (h:Plain j) (e:Edge i j) : coefficient (raise i) (raise j)= -coefficient i j := by
  obtain ⟨u,a,b⟩ := adj e
  have t : u≠0 := fun r => h (r ▸ (b.symm ▸ Finset.mem_insert_self _ _))
  rw [coefficient_eq (a:=u) (by simp [t,a]) (by rw [up,up,b,Finset.insert_comm]),coefficient_eq a b,
    up,Cube.parity_insert (before h e)]
  simp [Cube.swapSign,Fin.pos_iff_ne_zero.mpr t]

def incoming (h:Plain j) : Option (Incoming j) → Incoming (raise j)
  | none => ⟨j,boundary h⟩
  | some t => ⟨raise t.1,upperEdge h t.2⟩

theorem bijective (h:Plain j) : Bijective (incoming h) := by
  constructor
  · intro x y e
    have b := congrArg Sigma.fst e
    rcases x with _|x <;> rcases y with _|y
    · rfl
    · change j=raise y.1 at b;exact (marked y.1 (b ▸ h)).elim
    · change raise x.1=j at b;exact (marked x.1 (b.symm ▸ h)).elim
    change raise x.1=raise y.1 at b
    exact congrArg some (DeligneSubdiagram.identified x y
      ((undo (before h x.2)).symm.trans ((congrArg lower b).trans (undo (before h y.2)))))
  rintro ⟨l,e⟩
  obtain ⟨u,a,b⟩ := adj e
  rw [up] at b
  by_cases t:u=0
  · subst u
    have c : j=l := setAt_injective (by
      have z := congrArg (fun v:Finset (Vertex m) => v.erase 0) b
      rwa [Finset.erase_insert h,Finset.erase_insert a] at z)
    exact ⟨none,DeligneSubdiagram.identified _ _ c⟩
  have p : ¬Plain l := by
    have c := b ▸ Finset.mem_insert_self (0:Vertex m) (setAt j)
    exact not_not.mpr ((Finset.mem_insert.mp c).resolve_left (Ne.symm t))
  have q : Adj (lower l) j := by
    refine ⟨u,by simp [a],?_⟩
    have z := congrArg (fun v:Finset (Vertex m) => v.erase 0) b
    rw [Finset.erase_insert h,Finset.erase_insert_of_ne t] at z
    rwa [down]
  exact ⟨some ⟨lower l,make q⟩,DeligneSubdiagram.identified _ _ (restore p)⟩

end SharpPeriods.DeligneMarkedFaces


end

/-! ## Incidence formula with arbitrary coefficients -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneMarkedFaces
open Cech
open DeligneLine (G)
variable {m:ℕ}

theorem incidence {j:Index m} (h:Plain j) {V:Type} [AddCommGroup V] [Module ℂ V]
    (f:∀i,Edge i (raise j) → V) :
    ∑i,∑e,coefficient i (raise j) • f i e =
      f j (boundary h) - ∑i,∑e:Edge i j,coefficient i j • f (raise i) (upperEdge h e) := by
  let g (x:Incoming (raise j)) := coefficient x.1 (raise j) • f x.1 x.2
  let k := Equiv.ofBijective _ (bijective h)
  have b : g (k none)=f j (boundary h) := by
    change coefficient j (raise j) • _=_
    rw [cone_weight h (up j),one_smul];rfl
  have a (x:Incoming j) : g (k (some x))= -(coefficient x.1 j • f (raise x.1) (upperEdge h x.2)) := by
    change coefficient (raise x.1) (raise j) • _=_
    rw [opposite h x.2,neg_smul];rfl
  refine (Fintype.sum_sigma g).symm.trans ((k.sum_comp g).symm.trans ?_)
  rw [Fintype.sum_option,b]
  simp only [a,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [Fintype.sum_sigma]

structure Claims : Prop where
  split : ∀m,Bijective (fun x:G.Node × {j:Index m // Plain j} => atNode x.1 x.2.val)
  sign : ∀{m:ℕ}{j:Index m} (h:Plain j) {V:Type} [AddCommGroup V] [Module ℂ V]
    (f:∀i,Edge i (raise j) → V),
    ∑i,∑e,coefficient i (raise j) • f i e =
      f j (boundary h) - ∑i,∑e:Edge i j,coefficient i j • f (raise i) (upperEdge h e)
theorem verified : Claims := ⟨@match',@incidence⟩

end SharpPeriods.DeligneMarkedFaces
