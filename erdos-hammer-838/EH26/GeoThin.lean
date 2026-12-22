module

public import EH26.GeoLists

/-!
A transversal argument replacing the binomial incidence estimate. Among
m disjoint blocks of B points one can choose one point per block so that
each prescribed sublist surviving the choice has size at most log_B of
the number of prescribed lists. The proof also allows initial weights.
-/

@[expose] public section
namespace EH26.Geo.Thin
variable {α ι : Type}

def sum (l : List ι) (w : ι → Nat) := (l.map w).sum

theorem cons (i : ι) (l : List ι) (w : ι → Nat) :
    sum (i::l) w = w i + sum l w := by simp [sum]

theorem single {i : ι} {l : List ι} (hi : i ∈ l) (w : ι → Nat) : w i ≤ sum l w := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    rw [cons]
    rcases List.mem_cons.mp hi with rfl|h
    · omega
    · have := ih h; omega

theorem plus (l : List ι) (f g : ι → Nat) :
    sum l (fun i => f i + g i) = sum l f + sum l g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [cons,cons,cons,ih]; omega

theorem const (l : List ι) (c : Nat) : sum l (fun _ => c) = l.length*c := by
  induction l with
  | nil => simp [sum]
  | cons i l ih => rw [cons,ih,List.length_cons,Nat.succ_mul]; omega

theorem pick (l : List α) (f : α → Nat) (c : Nat)
    (ne : 0 < l.length) (h : sum l f ≤ l.length*c) : ∃ a ∈ l, f a ≤ c := by
  apply Classical.byContradiction
  intro no
  have bigger : l.length * (c+1) ≤ sum l f := by
    clear h ne
    induction l with
    | nil => simp [sum]
    | cons x l ih =>
      have a : c+1 ≤ f x := Nat.lt_of_not_ge (fun e => no ⟨x,by simp,e⟩)
      have b := ih (fun ⟨y,m,u⟩ => no ⟨y,by simp [m],u⟩)
      rw [cons,List.length_cons,Nat.succ_mul]
      omega
  rw [Nat.mul_succ] at bigger
  omega

open Classical in
noncomputable def charge (a : Option α) (W : Nat) (x : α) :=
  if a = some x then W else 0

theorem charge_bound (l : List α) (a : Option α) (W : Nat) (nd : l.Nodup) :
    sum l (charge a W) ≤ W := by
  induction l with
  | nil => simp [sum]
  | cons x l ih =>
    rw [cons]
    obtain ⟨n,t⟩ := List.nodup_cons.mp nd
    by_cases e : a = some x
    · subst a
      have eq : sum l (charge (some x) W) = 0 := by
        have m : l.map (charge (some x) W) = l.map (fun _ => 0) := by
          apply List.map_inj_left.mpr
          intro y hy
          have ne : x ≠ y := fun e => n (e ▸ hy)
          simp [charge,ne]
        unfold sum
        rw [m]
        exact (const l 0).trans (Nat.mul_zero _)
      simp [charge,eq] at *
    · rw [show charge a W x = 0 by simp [charge,e],Nat.zero_add]
      exact ih t

open Classical in
noncomputable def update (rest : List α) (B : Nat) (u : ι → List α)
    (w : ι → Nat) (x : α) (i : ι) :=
  if (u i).Sublist rest then w i else charge (u i).head? (B*w i) x

theorem mean (front rest : List α) (u : ι → List α) (w : ι → Nat)
    (l : List ι) (nd : front.Nodup) :
    sum front (fun x => sum l (update rest front.length u w x)) ≤ front.length * sum l w := by
  induction l with
  | nil =>
    change sum front (fun _ => 0) ≤ front.length * 0
    simp [const]
  | cons i l ih =>
    simp only [cons]
    rw [plus,Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    by_cases h : (u i).Sublist rest
    · simp only [update,if_pos h,const,Nat.le_refl]
    · simp only [update,if_neg h]
      exact charge_bound _ _ _ nd

theorem weighted {xs : List α} (nd : xs.Nodup) (B m : Nat) (pos : 0 < B)
    (room : m*B ≤ xs.length) (l : List ι) (u : ι → List α) (w : ι → Nat) :
    ∃ ys, ys.Sublist xs ∧ ys.length = m ∧
      ∀ i ∈ l, (u i).Sublist ys → B^(u i).length * w i ≤ sum l w := by
  classical
  induction m generalizing xs u w with
  | zero =>
    refine ⟨[],List.nil_sublist _,rfl,?_⟩
    intro i hi sub
    have e := List.eq_nil_of_subset_nil sub.subset
    simpa [e] using single hi w
  | succ m ih =>
    rw [Nat.succ_mul] at room
    let front := xs.take B
    let rest := xs.drop B
    have eq : front ++ rest = xs := List.take_append_drop _ _
    have len : front.length = B := by simp [front,Nat.min_eq_left (show B ≤ xs.length by omega)]
    have len' : m*B ≤ rest.length := by simp [rest]; omega
    have nd' : (front ++ rest).Nodup := eq.symm ▸ nd
    obtain ⟨left,right,sep⟩ := List.nodup_append.mp nd'
    have avg := mean front rest u w l left
    obtain ⟨x,hx,small⟩ := pick front _ _ (by omega) avg
    let v := fun i => if (u i).Sublist rest then u i else (u i).tail
    obtain ⟨ys,sy,ly,t⟩ := ih right len' v (update rest front.length u w x)
    have s : (x::ys).Sublist xs := by
      rw [← eq]
      exact List.sublist_append_iff.mpr ⟨[x],ys,rfl,List.singleton_sublist.mpr hx,sy⟩
    refine ⟨x::ys,s,by simp [ly],?_⟩
    intro i hi sub
    rcases List.sublist_cons_iff.mp sub with z|⟨r,e,z⟩
    · have stays := z.trans sy
      have b := t i hi (by simpa only [v,if_pos stays] using z)
      simp only [v,update,if_pos stays] at b
      exact Nat.le_trans b small
    · have forced : ¬(u i).Sublist rest := by
        intro a
        rw [e] at a
        exact sep x hx x (a.subset List.mem_cons_self) rfl
      have ev : v i = r := by simp only [v,if_neg forced]; rw [e]; rfl
      have ch : update rest front.length u w x i = B*w i := by
        unfold update
        rw [if_neg forced,e,len]
        simp [charge]
      have b := t i hi (ev.symm ▸ z)
      rw [ev,ch] at b
      rw [e,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
      exact Nat.le_trans b small

theorem sparse {xs : List α} (nd : xs.Nodup) (B m : Nat) (pos : 0 < B)
    (room : m*B ≤ xs.length) (l : List (List α)) :
    ∃ ys, ys.Sublist xs ∧ ys.length = m ∧
      ∀ zs ∈ l, zs.Sublist ys → B^zs.length ≤ l.length := by
  simpa [const] using weighted nd B m pos room l id (fun _ => 1)

end EH26.Geo.Thin
