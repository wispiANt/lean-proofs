module

public import Spanning.EulerPair
public import Spanning.EulerPeel

@[expose] public section
namespace Spanning.Euler
variable {α : Type} {E : List (α × α)} {p : α → Bool} {a b H : Nat}

/-- Impose balance at one vertex and retain only other selected ends. -/
def gate (p : α → Bool) (h : Nat) (f : List α → Nat) (s : List α) : Nat :=
  if (s.filter p).length = h then f (s.filter fun x => !p x) else 0

theorem Symmetric.gate {f : List α → Nat} (s : Symmetric f) (p : α → Bool) (h : Nat) :
    Symmetric (Euler.gate p h f) := by
  intro l r q
  unfold Euler.gate
  rw [(q.filter p).length_eq,s _ _ (q.filter (fun x => !p x))]

theorem contract (even : ((ends E).filter p).length = 2*H) :
    ∃ (C : List (α × α)) (L : List α) (r j : Nat),
      ((ends E).filter fun x => !p x).Perm (L ++ ends C) ∧
      L.length = 2*j ∧ H = r+j ∧ E.length = r+2*j+C.length ∧
      ∀ f : List α → Nat, Symmetric f →
        pairSum E (gate p H f) = 2^r * half j L (fun s => pairSum C (fun z => f (s++z))) := by
  obtain ⟨C,L,r,pm,len,pe⟩ := peel p E
  have sz := (List.filter_append_perm p (ends E)).length_eq
  rw [List.length_append,even,pm.length_eq,List.length_append,ends_length,ends_length] at sz
  refine ⟨C,L,r,H-r,pm,by omega,by omega,by omega,?_⟩
  intro f sym
  let g := fun (i : Nat) (s : List α) => if i = H then f s else 0
  have sg (i) : Symmetric (g i) := by
    intro s t q
    simp only [g,sym s t q]
  unfold gate
  rw [pe g sg,← star_half]
  congr 1
  apply star_ext
  intro i s _
  by_cases test : i+r = H
  · simp only [g,test,ite_true,show i+(H-r) = L.length by omega]
  simp only [g,ite_eq_right test,ite_eq_right (show i+(H-r) ≠ L.length by omega),pairSum_const,Nat.mul_zero]

/-- Comparisons valid for every pairing of the surviving ends hold before
eliminating the vertex, conditional on its balance. -/
theorem contract_compare {f g : List α → Nat}
    (even : ((ends E).filter p).length = 2*H) (sf : Symmetric f) (sg : Symmetric g)
    (test : ∀ R : List (α × α), (ends R).Perm ((ends E).filter fun x => !p x) →
      a*pairSum R f ≤ b*pairSum R g) :
    a*pairSum E (gate p H f) ≤ b*pairSum E (gate p H g) := by
  obtain ⟨C,L,r,j,pm,len,_,_,pe⟩ := contract even
  rw [pe f sf,pe g sg,Nat.mul_left_comm a,Nat.mul_left_comm b]
  apply Nat.mul_le_mul_left
  apply half_compare len (sf.remain C) (sg.remain C)
  intro F hF
  have q := test (F ++ C) (by
    rw [ends_append]
    exact (hF.append_right (ends C)).trans pm.symm)
  rwa [pairSum_append,pairSum_append] at q

theorem balance_fraction {M : Nat} (even : ((ends E).filter p).length = 2*H) (lim : H ≤ M) :
    central M * 2^E.length ≤ 4^M * pairSum E (gate p H (fun _ => 1)) := by
  obtain ⟨C,L,r,j,_,len,hr,sz,pe⟩ := contract even
  rw [pe _ (fun _ _ _ => rfl)]
  have eq : (fun _ : List α => pairSum C (fun _ => 1)) = fun _ => 2^C.length := by
    funext
    exact pairSum_one C
  rw [eq,half_const len,sz,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
  change central M * (2^r * 4^j * 2^C.length) ≤ _
  have le := Nat.mul_le_mul_left (2^r*2^C.length) (central_ratio (show j ≤ M by omega))
  calc
    _ = 2^r * 2^C.length * (central M * 4^j) := by ac_rfl
    _ ≤ _ := le
    _ = _ := by ac_rfl

theorem contract_lower {M : Nat} {g : List α → Nat}
    (even : ((ends E).filter p).length = 2*H) (lim : H ≤ M) (sg : Symmetric g)
    (test : ∀ R : List (α × α), (ends R).Perm ((ends E).filter fun x => !p x) →
      a*2^R.length ≤ b*pairSum R g) :
    (a*central M)*2^E.length ≤ (b*4^M)*pairSum E (gate p H g) := by
  have co := contract_compare (a := a) (b := b) (f := fun _ => 1) even
    (fun _ _ _ => rfl) sg (fun R pm => by rw [pairSum_one]; exact test R pm)
  have le := Nat.mul_le_mul_left a (balance_fraction even lim)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.le_trans le
  rw [Nat.mul_left_comm a,Nat.mul_left_comm b]
  exact Nat.mul_le_mul_left _ co

end Spanning.Euler
