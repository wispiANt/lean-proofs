module

public import Green24.Pairs

@[expose] public section

namespace Green24

variable {B U V : List Int} {P : List Copy}

/-- For one target the projection to y omits an element farthest from w/3. -/
theorem Data.single (D : Data B U V P) {e : Int} {W : List Int}
    (toW : ∀ p ∈ Slice P e, weight p ∈ W) (r : ∀ w ∈ W, w%3 ≠ 0)
    (one : W.length = 1) : cnt P e < B.length := by
  obtain ⟨w,rfl⟩ := List.length_eq_one_iff.mp one
  have nw := r w (by simp)
  have eq : ∀ p ∈ Slice P e, p.1 + 2*p.2 = w := by
    intro p hp
    simpa [weight] using toW _ hp
  let d (x : Int) := (3*x-w).natAbs
  have pos : B.map d ≠ [] := List.ne_nil_of_length_pos (by simpa using D.pos)
  obtain ⟨x,hx,hmax⟩ := List.mem_map.mp (List.max_mem pos)
  have sub (p : Copy) (hp : p ∈ Slice P e) : p.2 ∈ B.erase x := by
    obtain ⟨a,b,_⟩ := D.fits p (in_row.mp hp).1
    have ge : d p.1 ≤ d x := by
      rw [hmax]
      exact List.le_max_of_mem (List.mem_map.mpr ⟨_,a,rfl⟩)
    have h := eq p hp
    unfold d at ge
    exact (List.mem_erase_of_ne (show p.2 ≠ x by omega)).mpr b
  have h := mapBound (show (Slice P e).Nodup from D.np.filter _) Prod.snd sub
    (by intro p a q b h; have := eq _ a; have := eq _ b; exact Prod.ext (by omega) h)
  rw [List.length_erase_of_mem hx] at h
  have := D.pos
  unfold cnt
  omega

theorem hmono {a b : Nat} (h : a ≤ b) : H a ≤ H b :=
  Nat.div_le_div_right (Nat.mul_le_mul h h)

theorem hstep {m w : Nat} (m2 : 2 ≤ m) (pos : 0 < w) :
    H (m-w) < H m := by
  have a := hmono (show m-w ≤ m-1 by omega)
  have b : m*m+1 = (m-1)*(m-1)+2*m := by
    cases m with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one]; grind
  unfold H at *
  omega

theorem hsmall {m : Nat} (h : m ≤ 1) : H m = 0 := by
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl <;> rfl

theorem kbudget {m u v : Nat} (m2 : 2 ≤ m) (pos : 0 < u+v) :
    K m + H (m-u) + H (m-v) ≤ m*m := by
  have x := hmono (Nat.sub_le m u)
  have y := hmono (Nat.sub_le m v)
  have h : H (m-u) < H m ∨ H (m-v) < H m := by
    by_cases a : 0 < u
    · exact .inl (hstep m2 a)
    · exact .inr (hstep m2 (by omega))
  unfold K
  split
  · subst m
    change 16 + 1 + 1 + _ + _ ≤ 49
    change _ ≤ 16 at x y
    have : H 7 = 16 := rfl
    omega
  · unfold H at *
    omega

/-- The two strict tests and the rational comparison from EXACT (5). -/
def Critical (m z w x : Nat) : Prop :=
  0 < w ∧ z < x + H (m-w) ∧ m*m ≤ 3*x + (m-w)*(m-w)

theorem noncritical {m z w x : Nat} (hz : z ≤ H m)
    (empty : x ≤ 0 ∨ 0 < w) (nc : ¬Critical m z w x) :
    x + H (m-w) ≤ H m ∧
    (0 < w → x + H (m-w) = H m → z = H m ∨ 3*H m < m*m) := by
  have gap := remSq m
  have drop := remSq (m-w)
  have le := hmono (Nat.sub_le m w)
  unfold Critical H at *
  omega

theorem Data.quiet (D : Data B U V P) (st : StrengthenedBelow B.length)
    (seven : B.length ≠ 7)
    (n₁ : ¬ Critical B.length (Total B) U.length (cnt P 1))
    (n₂ : ¬ Critical B.length (Total B) V.length (cnt P 2)) :
    Budget B.length U.length V.length P.length := by
  have a := (D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)).2
  have b := (D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)).2
  have em {x w : Nat} (h : x ≤ Match B * w) : x ≤ 0 ∨ 0 < w := by
    cases w with
    | zero => simp at h; omega
    | succ w => omega
  obtain ⟨a₁,a₂⟩ := noncritical (total_le B) (em a) n₁
  obtain ⟨b₁,b₂⟩ := noncritical (total_le B) (em b) n₂
  have h := D.internal st
  have := D.inside_cap
  have := D.nonempty
  have r : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  have cap : 3 * H B.length ≤ B.length * B.length := by unfold H; omega
  unfold K at h
  rw [if_neg seven] at h
  unfold Budget
  omega

theorem Data.gap (D : Data B U V P) {e : Int} (he : e = 1 ∨ e = 2)
    {W : List Int} (toW : ∀ p ∈ Slice P e, weight p ∈ W)
    (crit : Critical B.length (Total B) W.length (cnt P e)) :
    2 ≤ B.length - W.length ∧ 0 < Total B := by
  obtain ⟨cap,width⟩ := D.outside_cap he toW
  obtain ⟨pos,loss,large⟩ := crit
  have small : 2 ≤ B.length - W.length := by
    by_cases h : B.length - W.length ≤ 1
    · rw [hsmall h] at loss
      omega
    · omega
  have := hstep (show 2 ≤ B.length by omega) pos
  unfold H at this
  omega


private theorem three_rows (a b c : Nat) (s : a+b+c = 3)
    (h : 2 ≤ overlap a b c) : Z a b c = 3 := by
  unfold overlap at h
  have : a = 1 ∧ b = 1 ∧ c = 1 := by omega
  obtain ⟨rfl,rfl,rfl⟩ := this
  rfl

theorem Data.three (D : Data B U V P) (m : B.length = 3) {e : Int}
    (he : e = 1 ∨ e = 2) {W : List Int} (toW : ∀ p ∈ Slice P e, weight p ∈ W)
    (r : ∀ w ∈ W, w%3 ≠ 0) :
    ¬ Critical B.length (Total B) W.length (cnt P e) := by
  intro crit
  have := (D.gap he toW crit).1
  obtain ⟨pos,loss,large⟩ := crit
  have w : W.length = 1 := by omega
  have x := D.single toW r w
  have y := (D.outside_cap he toW).2
  rw [w,Nat.mul_one] at y
  rw [m,w] at loss large
  change Total B < cnt P e + 1 at loss
  have z := three_rows (size B 0) (size B 1) (size B 2) ((rows id B).trans m)
    (by change 2 ≤ Match B; omega)
  change Total B = 3 at z
  omega

theorem base_four : StrengthenedBelow 4 := by
  intro B U V nb nu nv ru rv lt pos nonempty P np fits
  by_cases m : B.length < 3
  · exact base B U V nb nu nv ru rv m pos nonempty P np fits
  have D : Data B U V P := ⟨nb,nu,nv,ru,rv,pos,nonempty,np,fits⟩
  have len : B.length = 3 := by omega
  exact D.quiet (by rw [len]; exact base) (by omega)
    (D.three len (.inl rfl) (W := U) (fun _ => D.first) (by intro x h; rw [ru x h]; decide))
    (D.three len (.inr rfl) (W := V) (fun _ => D.second) (by intro x h; rw [rv x h]; decide))

theorem shorter {m n : Nat} (h : m ≤ n) (st : StrengthenedBelow n) :
    StrengthenedBelow m := by
  intro B U V nb nu nv ru rv lt
  exact st B U V nb nu nv ru rv (by omega)

theorem maximum_four (n : Nat) (hn : 1 ≤ n) (h : n ≤ 4) :
    Maximum n (target n) :=
  maximum_of_strengthened n (shorter h base_four) hn

end Green24
