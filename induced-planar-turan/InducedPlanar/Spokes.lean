module

public import InducedPlanar.Soundness
public import InducedPlanar.MatrixBits
public import Mathlib.Data.List.Rotate

@[expose] public section

open List Replay
namespace PlanarTuran

def mask (l : List ℕ) := (l.map bit).sum
@[simp] theorem mask_nil : mask [] = 0 := rfl
@[simp] theorem mask_cons (a : ℕ) (l : List ℕ) : mask (a::l) = bit a + mask l := by simp [mask]
@[simp] theorem mask_append (s t : List ℕ) : mask (s++t) = mask s + mask t := by simp [mask]
theorem mask_perm {s t : List ℕ} (h : s ~ t) : mask s = mask t := (h.map bit).sum_eq

theorem mask_mem {l : List ℕ} (h : l.Nodup) (j : ℕ) :
    (mask l).testBit j = true ↔ j ∈ l := by
  induction l generalizing j with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := nodup_cons.mp h
    have e : bit a + mask l = bit a ||| mask l := by
      apply sum_disjoint
      intro i hi
      simp only [bit_at,decide_eq_true_eq] at hi
      subst i
      exact fun h => ha ((ih hl a).mp h)
    rw [mask_cons,e,Nat.testBit_or, Bool.or_eq_true, bit_at, decide_eq_true_eq, ih hl j, mem_cons, eq_comm (a := a) (b := j)]

theorem mask_bound {n : ℕ} {l : List ℕ} (h : l.Nodup) (hl : ∀ i ∈ l, i < n) :
    mask l < 2^n := by
  suffices mask l = mask l % 2^n from this ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp [hi]
  have hne : i ∉ l := fun e => hi (hl i e)
  simp [hi,show (mask l).testBit i = false from Bool.eq_false_iff.mpr
    (fun he => hne ((mask_mem h i).mp he))]

variable {P : ℕ → Prop} {n base v first d ns : ℕ}

private theorem cut_at (s : List ℕ) (a : ℕ) (t : List ℕ) (i x : ℕ)
    (h : Cuts P n base v first d x (mask (s++a::t)) i (s++a::t)) :
    let k := i+s.length+1
    let test := fun z => P (split base v n (x+mask s+bit a) z)
    2 ≤ k → (2*k ≤ d → test (mask t)) ∧
      (2*k ≤ d+1 → test (mask t+first) ∧ test (mask t+bit a)) ∧
      (2*k ≤ d+2 → test (mask t+bit a+first)) := by
  induction s generalizing x i with
  | nil =>
    simp only [nil_append,Cuts,mask_cons,Nat.add_sub_cancel_left] at h
    simpa using h.1
  | cons b s ih =>
    rw [cons_append,Cuts,mask_cons,Nat.add_sub_cancel_left] at h
    have e := ih (i+1) (x+bit b) h.2
    simp only [length_cons,mask_cons,← Nat.add_assoc] at e ⊢
    simpa only [Nat.add_right_comm i 1 s.length] using e

private theorem rot_at (l : List ℕ) (i k : ℕ) (hi : i < k)
    (h : Rotations P n base v ns d l k) {a : ℕ} {r : List ℕ} (he : l.rotate i = a::r) :
    Cuts P n base v (bit a) d 0 ns 0 (a::r) := by
  induction k generalizing l i with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil => simp at he
    | cons b l =>
      cases i with
      | zero =>
        rw [rotate_zero] at he
        cases he
        exact h.1
      | succ i =>
        rw [rotate_cons_succ] at he
        exact ih _ i (by omega) h.2 he

private theorem use_cut {l : List ℕ} {X Y : ℕ → Bool}
    (h : Rotations P n base v (mask l) l.length l l.length)
    (hle : (l.filter X).length ≤ (l.filter Y).length)
    (a b : ℕ) (m t : List ℕ) (hr : l ~r (a :: (m ++ b::t)))
    (hx : (a::(m++b::t)).filter X = a::(m++[b]))
    (hy : (a::(m++b::t)).filter Y =
      (if Y a then [a] else []) ++ (if Y b then [b] else []) ++ t) :
    P (split base v n (mask (l.filter X)) (mask (l.filter Y))) := by
  have pm := hr.perm
  have len := pm.length_eq
  have mx := mask_perm (pm.filter X)
  have my := mask_perm (pm.filter Y)
  rw [mx,my,hx,hy]
  rw [(pm.filter X).length_eq,(pm.filter Y).length_eq,hx,hy] at hle
  obtain ⟨i,hi⟩ := hr
  have pos : l.length > 0 := by simp [len]
  have hu := rot_at l (i%l.length) _ (Nat.mod_lt _ pos) h ((rotate_mod _ _).trans hi)
  rw [mask_perm pm] at hu
  have eq : (a::m) ++ b::t = a::(m++b::t) := rfl
  rw [← eq] at hu
  obtain ⟨hn,ho,hb⟩ := cut_at (a::m) b t 0 0 hu (by simp)
  rw [len] at hn ho hb
  cases ea : Y a <;> cases eb : Y b <;>
    simp only [ea,eb,Bool.false_eq_true,↓reduceIte,length_append,length_cons,length_nil,
      mask_append,mask_cons,mask_nil,Nat.zero_add,Nat.add_zero] at hle hn ho hb ⊢
  · convert hn (by omega) using 2 ; omega
  · convert (ho (by omega)).2 using 2 <;> omega
  · convert (ho (by omega)).1 using 2 <;> omega
  · convert hb (by omega) using 2 <;> omega


private theorem firstMark {l : List ℕ} {X : ℕ → Bool} (h : 0 < (l.filter X).length) :
    ∃ s a t, l = s ++ a::t ∧ s.filter X = [] ∧ X a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    by_cases hb : X b
    · exact ⟨[],b,l,rfl,rfl,hb⟩
    obtain ⟨s,a,t,he,hs,ha⟩ := ih (by simpa [hb] using h)
    exact ⟨b::s,a,t,by simp [he],by simp [hs,hb],ha⟩

/-- Put a spoke missed by the shorter side last. An opposite mark
strictly between the extreme short marks would complete an alternation. -/
theorem selectSpokes {l : List ℕ} {X Y : ℕ → Bool}
    (h : Rotations P n base v (mask l) l.length l l.length)
    (h3 : 3 ≤ l.length)
    (h2 : 2 ≤ (l.filter X).length)
    (hle : (l.filter X).length ≤ (l.filter Y).length)
    (cover : ∀ a ∈ l, X a ∨ Y a)
    (triple : ∀ a b c, [a,b,c] <+ l → X a → X b → X c → Y a → Y b → Y c → False)
    (alt : ∀ r, l ~r r → ∀ a b c d, [a,b,c,d] <+ r → X a → Y b → X c → Y d → False) :
    P (split base v n (mask (l.filter X)) (mask (l.filter Y))) := by
  have miss : ∃ z ∈ l, ¬ X z := by
    by_contra! hall
    have allx := filter_eq_self.mpr hall
    rw [allx] at hle
    have ally := length_filter_eq_length_iff.mp (le_antisymm (length_filter_le Y l) hle)
    match l with
    | a::b::c::t =>
      exact triple a b c (by simp) (hall _ (by simp)) (hall _ (by simp))
        (hall _ (by simp)) (ally _ (by simp)) (ally _ (by simp)) (ally _ (by simp))
    | [] | [_] | [_,_] => simp at h3
  obtain ⟨z,hz,ez⟩ := miss
  have yz := (cover z hz).resolve_left ez
  obtain ⟨u,w,eq,_⟩ := eq_append_cons_of_mem hz
  have rot : l ~r ((w++u)++[z]) := by
    rw [eq]
    exact ((isRotated_append (l := u) (l' := z::w))).trans
      (isRotated_concat z (w++u)).symm
  rw [(rot.perm.filter X).length_eq,filter_append] at h2
  rw [show [z].filter X = [] by simp [ez], append_nil] at h2
  obtain ⟨s,a,r,er,es,xa⟩ := firstMark (show 0 < ((w++u).filter X).length by omega)
  rw [er, filter_append,es] at h2
  simp [xa] at h2
  obtain ⟨t,b,m,em,et,xb⟩ := firstMark (show 0 < (r.reverse.filter X).length by
    rw [filter_reverse,length_reverse]; omega)
  have er' : r = m.reverse ++ b::t.reverse := by
    simpa using congrArg List.reverse em
  rw [er,er'] at rot
  let T := (t.reverse ++ [z]) ++ s
  have hr : l ~r (a::(m.reverse ++ b::T)) := by
    rw [append_assoc] at rot
    simpa [T,append_assoc] using rot.trans isRotated_append
  have ym : m.reverse.filter Y = [] := by
    apply filter_eq_nil_iff.mpr
    intro j hj yj
    have sub : [a,j,b,z] <+ (s ++ a::(m.reverse ++ b::t.reverse)) ++ [z] := by
      apply Sublist.append_right (l := [z]) (l₁ := [a,j,b])
      apply sublist_append_of_sublist_right
      apply Sublist.cons_cons
      exact (singleton_sublist.mpr hj).append (singleton_sublist.mpr mem_cons_self)
    exact alt _ rot _ _ _ _ sub xa yj xb yz
  have xt : T.filter X = [] := by simp [T,et,ez,es]
  have xm : m.reverse.filter X = m.reverse := by
    apply filter_eq_self.mpr
    intro j hj
    exact (cover j (hr.mem_iff.mpr (by simp [hj]))).resolve_right (filter_eq_nil_iff.mp ym j hj)
  have yt : T.filter Y = T := by
    apply filter_eq_self.mpr
    intro j hj
    exact (cover j (hr.mem_iff.mpr (by simp [hj]))).resolve_left (filter_eq_nil_iff.mp xt j hj)
  apply use_cut h hle a b m.reverse T hr
  · simp [xa,xb,xm,xt]
  · cases ea : Y a <;> cases eb : Y b <;> simp [ea,eb,ym,yt]

end PlanarTuran
