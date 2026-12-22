module

public import EH26.GeoMin

/-!
A Pascal recursion for the steep-join construction. One block of m levels
and a prescribed number i of left branches has binomially many leaves.
Every leaf carries a copy of an arbitrary base set. The paid branches
on the cup side and the cap side have complementary budgets.
-/

@[expose] public section
namespace EH26.Geo.Pascal
open Erdos838.Geometry

def paths : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, i + 1 => paths m i + paths m (i + 1)

theorem outside {m i : Nat} (lt : m < i) : paths m i = 0 := by
  induction m generalizing i with
  | zero => cases i <;> simp_all [paths]
  | succ m ih =>
    cases i with
    | zero => omega
    | succ i => rw [paths,ih (i:=i) (by omega),ih (i:=i+1) (by omega)]

theorem edge (m : Nat) : paths m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [paths,ih,outside (Nat.lt_succ_self _)]

def row (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => row m i + paths m i

theorem row_step (m t : Nat) :
    row (m+1) (t+1) = row m t + row m (t+1) := by
  induction t with
  | zero => simp [row,paths]
  | succ t ih =>
    rw [row,ih,paths,show row m (t+1+1) = row m (t+1) + paths m (t+1) from rfl, show row m (t+1) = row m t + paths m t from rfl]
    omega

theorem row_sum (m : Nat) : row m (m+1) = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [row_step,show row m (m+1+1) = row m (m+1) + paths m (m+1) from rfl,outside (Nat.lt_succ_self _),ih,Nat.pow_succ]
    omega

theorem wide {m h : Nat} (large : (m+1)*2^h ≤ 2^m) :
    ∃ i ≤ m, 2^h ≤ paths m i := by
  apply Classical.byContradiction
  intro no
  have lt (i : Nat) (hi : i ≤ m) : paths m i < 2^h :=
    Nat.lt_of_not_ge (fun a => no ⟨i,hi,a⟩)
  have bound (t : Nat) (ht : t ≤ m) : row m (t+1) < (t+1)*2^h := by
    induction t with
    | zero => simpa [row] using lt 0 ht
    | succ t ih =>
      rw [row,Nat.succ_mul]
      exact Nat.add_lt_add (ih (by omega)) (lt _ ht)
  have v := bound m (Nat.le_refl _)
  rw [row_sum] at v
  omega

theorem paths_le (m i : Nat) : paths m i ≤ 2^m := by
  induction m generalizing i with
  | zero => cases i <;> simp [paths]
  | succ m ih =>
    cases i with
    | zero => exact Nat.pow_pos (by decide)
    | succ i =>
      rw [paths,Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add (ih _) (ih _)

/-- If one direction uses a cross edge the costly side pays for its
opposite endpoint. Put R bits on that side and two bits on both sides. -/
private theorem step {a b C n R i m : Nat}
    (ha : a ≤ C*2^(i*R + 2*m)) (hb : b ≤ C*2^((i+1)*R + 2*m))
    (hn : n ≤ 2^R) : a+b+a*n ≤ C*2^((i+1)*R + 2*(m+1)) := by
  have u : a ≤ C*2^((i+1)*R + 2*m) := Nat.le_trans ha
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul i R]; omega)))
  have v := Nat.mul_le_mul ha hn
  rw [Nat.mul_assoc,← Nat.pow_add,show i*R + 2*m + R = (i+1)*R + 2*m by grind] at v
  rw [show (i+1)*R + 2*(m+1) = ((i+1)*R + 2*m) + 2 by omega,Nat.pow_add,
    ← Nat.mul_assoc]
  omega

theorem block {xs : List Point} (v : Valid xs) {m i R : Nat}
    (hi : i ≤ m) (room : xs.length * 2^m ≤ 2^R) :
    ∃ zs, Valid zs ∧ zs.length = xs.length * paths m i ∧
      count zs .cup ≤ count xs .cup * 2^(i*R + 2*m) ∧
      count zs .cap ≤ count xs .cap * 2^((m-i)*R + 2*m) := by
  have base {a b : Nat} : a ≤ a * 2^b :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  induction m generalizing i with
  | zero =>
    have e : i = 0 := by omega
    exact ⟨xs,v,by simp [e,paths],base,base⟩
  | succ m ih =>
    by_cases e : i = m+1
    · exact ⟨xs,v,by simp [e,edge],base,base⟩
    cases i with
    | zero => exact ⟨xs,v,by simp [paths],base,base⟩
    | succ i =>
      have small : xs.length * 2^m ≤ 2^R := Nat.le_trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) room
      obtain ⟨l,vl,el,cl,al⟩ := ih (i:=i) (by omega) small
      obtain ⟨r,vr,er,cr,ar⟩ := ih (i:=i+1) (by omega) small
      obtain ⟨zs,hz,ez,c,a⟩ := join vl vr
      have ll : l.length ≤ 2^R := el ▸ Nat.le_trans
        (Nat.mul_le_mul_left _ (paths_le m i)) small
      have rr : r.length ≤ 2^R := er ▸ Nat.le_trans
        (Nat.mul_le_mul_left _ (paths_le m (i+1))) small
      refine ⟨zs,hz,by rw [ez,el,er,paths,Nat.mul_add],Nat.le_trans c (step cl cr rr),?_⟩
      rw [Nat.add_comm (count l .cap),Nat.mul_comm l.length] at a
      have al' : count l .cap ≤ count xs .cap * 2^((m-(i+1)+1)*R + 2*m) := by
        rw [show m-(i+1)+1 = m-i by omega]
        exact al
      have bound := Nat.le_trans a (step ar al' ll)
      rwa [show m-(i+1)+1 = m+1-(i+1) by omega] at bound

end EH26.Geo.Pascal
