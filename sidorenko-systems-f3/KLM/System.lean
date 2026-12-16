module

public import KLM.Basic

@[expose] public section

noncomputable section
namespace KLM.Connected
open Finset

theorem num_vars : Fintype.card I = 36 := by simp [I,B,C]
theorem rows : Fintype.card Row = 13 := by simp [Row,B]

variable {G : Type} [AddCommGroup G]

theorem equations (x : I → F) :
    P x ↔ (∑ i, total x i) = 0 ∧ ∀ i j, diff x i j = diff x i 0 := by
  constructor
  · intro h
    refine ⟨congrFun h none,?_⟩
    intro i j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact sub_eq_zero.mp (congrFun h (some (i,j)))
  · rintro ⟨h,h'⟩
    funext r
    rcases r with _ | ⟨i,j⟩
    · exact h
    · exact sub_eq_zero.mpr (h' i j.succ)

theorem full_rank : Function.Surjective system := by
  intro r
  let x : I → F
    | (i,none,true) => if i = 0 then r none else 0
    | (i,some j,true) => Fin.cases 0 (fun k => r (some (i,k))) j
    | _ => 0
  refine ⟨x,?_⟩
  change matrix x = _
  funext k
  rcases k with _ | ⟨i,j⟩ <;> simp [matrix,total,diff,x]

/-- A separate offset for each pair, a common difference per group,
and two freely chosen group totals. -/
abbrev Local (G : Type) := G × G × (C → G)
abbrev Params (G : Type) := G × G × (B → Local G)
def part (s : G) (u : Local G) : Option C × Bool → G
  | (none,true) => u.2.1
  | (none,false) => s-u.1-u.2.1
  | (some j,true) => u.1 + u.2.2 j
  | (some j,false) => u.2.2 j

def param (p : Params G) (i : I) :=
  part (![p.1,p.2.1,-p.1-p.2.1] i.1) (p.2.2 i.1) i.2

@[simp] lemma diff_part (p : Params G) (i : B) (j : C) :
    diff (param p) i j = (p.2.2 i).1 := by simp [diff,param,part]

@[simp] lemma total_part (p : Params G) (i : B) :
    total (param p) i = ![p.1,p.2.1,-p.1-p.2.1] i := by
  rw [total,diff_part]
  simp only [param,part]; abel

lemma valid (p : Params F) : P (param p) := by
  rw [equations]
  simp [Fin.sum_univ_succ]

lemma param_inj : Function.Injective (@param G _) := by
  let read (x : I → G) : Params G :=
    (total x 0,total x 1,fun i => (diff x i 0,x (i,none,true),fun j => x (i,some j,false)))
  have h : Function.LeftInverse read param := by
    intro p
    simp only [read,total_part,diff_part]
    rfl
  exact h.injective

/-- Vary one pair or one of the free x entries. -/
def pulse (i : B) (j : Option C) : I → F := param (0,0,fun k =>
  (0, if (k,none) = (i,j) then 1 else 0, fun l => if (k,some l) = (i,j) then 1 else 0))

lemma pulse_val (i k : B) (j l : Option C) (b : Bool) :
    pulse i j (k,l,b) = if (k,l) = (i,j) then
      (if l = none ∧ b = false then -1 else 1) else 0 := by
  have z (t : B) : (![0,0,(0:F)] : B → F) t = 0 := by fin_cases t <;> simp
  cases l <;> cases b <;> simp [pulse,param,part,z]; split <;> simp_all

theorem irredundant : Irredundant P := by
  rintro ⟨i,j,b⟩ ⟨k,l,c⟩ ne
  by_cases eq : (k,l) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have bc : b ≠ c := fun h => ne (by rw [h])
    cases l with
    | none =>
      refine ⟨pulse k none,valid _,?_⟩
      cases b <;> cases c <;> simp_all [pulse_val] <;> decide
    | some j =>
      refine ⟨param (0,0,fun _ => (1,0,0)),valid _,?_⟩
      cases b <;> cases c <;> simp_all [param,part]
  · refine ⟨pulse i j,valid _,?_⟩
    rw [pulse_val,pulse_val,if_neg eq,if_pos rfl]
    split <;> simp

/-- A block decomposition would make the kernel invariant under masking
by the indicator of either block. Even arbitrary diagonal multipliers
preserving the kernel are constant. -/
theorem rigid (m : I → F) (hm : ∀ x, P x → P (m*x)) :
    ∀ i, m i = m (0,none,true) := by
  have test (s t : F) (u : B → Local F) :=
    (equations _).mp (hm _ (valid (s,t,u)))
  have localSum (x : I → F) (hx : P x) (i : B)
      (out : ∀ k, k ≠ i → ∀ j b, x (k,j,b) = 0) :
      total (m*x) i = 0 := by
    have h := ((equations _).mp (hm _ hx)).1
    rw [sum_eq_single i] at h
    · exact h
    · intro k _ hk; simp [total,diff,out k hk]
    · simp
  have pulseSum (i : B) (j : Option C) : total (m*pulse i j) i = 0 :=
    localSum (pulse i j) (valid _) i (by intro k hk l b; simp [pulse_val,hk])
  have xeq (i : B) : m (i,none,true) = m (i,none,false) := by
    simpa [total,diff,pulse_val,← sub_eq_add_neg,sub_eq_zero] using pulseSum i none
  have xall (i : B) : m (i,none,false) = m (0,none,true) := by
    have h := (test 1 0 0).1
    have h' := (test 0 1 0).1
    simp [Fin.sum_univ_succ,total,diff,param,part,← sub_eq_add_neg,sub_eq_zero] at h h'
    rw [xeq]
    fin_cases i
    · rfl
    · exact h'.trans h.symm
    · exact h.symm
  have yall (i : B) (j : C) : m (i,some j,true) = m (0,none,true) := by
    let u : B → Local F := fun k => (if k = i then 1 else 0,0,0)
    have z (k : B) : (![0,0,(0:F)] : B → F) k = 0 := by fin_cases k <;> simp
    have ht := localSum (param (0,0,u)) (valid _) i (by
      intro k hk l b; cases l <;> cases b <;> simp [param,part,u,z,hk])
    have e := (test 0 0 u).2 i j
    simp [diff,param,part,u] at e
    rw [e]
    symm
    simpa [total,diff,param,part,u,z,xall,neg_add_eq_zero] using ht
  rintro ⟨i,(_|j),(_|_)⟩
  · exact xall i
  · exact (xeq i).trans (xall i)
  · have h := ((equations _).mp (hm (pulse i (some j)) (valid _))).2 i j
    have h0 : diff (m * pulse i (some j)) i 0 = 0 := by
      simpa [total,pulse_val] using pulseSum i (some j)
    rw [h0] at h
    rw [diff,Pi.mul_apply,Pi.mul_apply,pulse_val,pulse_val] at h
    simp [sub_eq_zero,yall] at h
    exact h.symm
  · exact yall i j
end KLM.Connected
