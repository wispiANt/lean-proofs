module

public import Green24.Critical

@[expose] public section

namespace Green24

/-- Increasing a width may remove the bonus, but in that case
the reduction in the squared gap recovers at least one unit. -/
theorem Budget.mono {m u v u' v' t : Nat} (h : Budget m u v t)
    (a : u ≤ u') (b : v ≤ v') : Budget m u' v' t := by
  have x := hmono (show m-u' ≤ m-u by omega)
  have y := hmono (show m-v' ≤ m-v by omega)
  unfold Budget bonus at *
  split at h
  · rename_i eq
    obtain ⟨rfl,one⟩ := eq
    have val (w : Nat) : H (6-w) ≤ 12 ∧ (0 < w → H (6-w) ≤ 8) ∧
        (1 < w → H (6-w) ≤ 5) := by
      exact ⟨hmono (Nat.sub_le 6 w), fun hw => hmono (show 6-w ≤ 5 by omega),
        fun hw => hmono (show 6-w ≤ 4 by omega)⟩
    have := val u'
    have := val v'
    have hu : H (6-u) + H (6-v) = 20 := by
      rcases (show u=0 ∧ v=1 ∨ u=1 ∧ v=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    split <;> omega
  · omega

def half (p x : Int) := (p-x)/2
def trim (p : Int) (W : List Int) :=
  (W.filter fun w => decide (w%2 = p)).map (half (3*p))

theorem trim_le (p : Int) (W : List Int) : (trim p W).length ≤ W.length := by
  unfold trim
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem trim_mem {p w : Int} {W : List Int} (hw : w ∈ W) (e : w%2 = p) :
    half (3*p) w ∈ trim p W :=
  List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,decide_eq_true e⟩,rfl⟩

theorem trim_nd {W : List Int} (p : Int) (nd : W.Nodup) : (trim p W).Nodup := by
  unfold trim List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (nd.filter _)
  intro x y hx hy ne eq
  have a := of_decide_eq_true (List.mem_filter.mp hx).2
  have b := of_decide_eq_true (List.mem_filter.mp hy).2
  unfold half at eq
  omega

theorem trim_mod {W : List Int} {e : Int} (p : Int) (r : ∀ w ∈ W, w%3 = e) :
    ∀ w ∈ trim p W, w%3 = e := by
  intro w h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨a,b⟩ := List.mem_filter.mp hx
  have := r x a
  have := of_decide_eq_true b
  unfold half
  omega

def compress (p : Int) (q : Copy) : Copy := (half p q.1,half p q.2)

variable {B U V : List Int} {P : List Copy}

theorem Data.halve (D : Data B U V P) {p : Int} (same : ∀ x ∈ B, x%2 = p)
    (ne : 0 < (trim p U).length + (trim p V).length) :
    Data (B.map (half p)) (trim p U) (trim p V) (P.map (compress p)) := by
  refine ⟨?_,trim_nd p D.nu,trim_nd p D.nv,trim_mod p D.ru,trim_mod p D.rv,
    by simpa using D.pos,ne,?_,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ D.nb
    intro x y hx hy ne eq
    have := same x hx
    have := same y hy
    unfold half at eq
    omega
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ D.np
    intro a b ha hb ne eq
    obtain ⟨x,y,_⟩ := D.fits _ ha
    obtain ⟨z,w,_⟩ := D.fits _ hb
    have := same _ x
    have := same _ y
    have := same _ z
    have := same _ w
    simp [compress,half] at eq
    exact ne (Prod.ext (by omega) (by omega))
  · intro q h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,y,t⟩ := D.fits _ ha
    have := same _ x
    have := same _ y
    refine ⟨List.mem_map.mpr ⟨_,x,rfl⟩,List.mem_map.mpr ⟨_,y,rfl⟩,?_⟩
    have eq : weight (compress p a) = half (3*p) (weight a) := by
      simp [weight,compress,half]; omega
    have e : weight a % 2 = p := by unfold weight; omega
    rw [eq]
    rcases t with ⟨z,hz,r⟩|u|v
    · have := same _ hz
      exact .inl ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,by unfold half; omega⟩
    · exact .inr (.inl (trim_mem u e))
    · exact .inr (.inr (trim_mem v e))

theorem Data.no_outside (D : Data B U V P) (st : StrengthenedBelow B.length)
    (m : 2 ≤ B.length) (a : cnt P 1 = 0) (b : cnt P 2 = 0) :
    Budget B.length U.length V.length P.length := by
  have := D.internal st
  have := kbudget m D.nonempty
  have r : cnt P 0 + cnt P 1 + cnt P 2 = P.length := rows weight P
  unfold Budget
  omega

/-- Remaining induction step, with both splittings nontrivial. -/
def SplitStep (m : Nat) : Prop :=
  StrengthenedBelow m →
  ∀ {B U V : List Int} {P : List Copy}, Data B U V P → B.length = m →
    (¬ ∃ p, ∀ x ∈ B, x%2 = p) → 0 < Total B →
    (m = 7 ∨ Critical m (Total B) U.length (cnt P 1) ∨
      Critical m (Total B) V.length (cnt P 2)) →
    Budget m U.length V.length P.length

private theorem descend (m : Nat) (hm : 4 ≤ m) (st : StrengthenedBelow m)
    (step : SplitStep m) (t : Nat)
    (D : Data B U V P) (len : B.length = m)
    (small : ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ (x-y).natAbs = t) :
    Budget m U.length V.length P.length := by
  induction t using Nat.strongRecOn generalizing B U V P with
  | ind t ih =>
    have stB : StrengthenedBelow B.length := by rw [len]; exact st
    by_cases none : cnt P 1 = 0 ∧ cnt P 2 = 0
    · rw [← len]
      exact D.no_outside stB (by omega) none.1 none.2
    have z : 0 < Total B := by
      have := (D.outside_cap (.inl rfl) (W := U) (fun _ => D.first)).1
      have := (D.outside_cap (.inr rfl) (W := V) (fun _ => D.second)).1
      omega
    by_cases h : ∃ p, ∀ x ∈ B, x%2 = p
    · obtain ⟨p,same⟩ := h
      have ne : 0 < (trim p U).length + (trim p V).length := by
        have aux (W : List Int) (e : Int) (toW : ∀ q ∈ Slice P e, weight q ∈ W)
            (pos : 0 < cnt P e) : 0 < (trim p W).length := by
          obtain ⟨q,hq⟩ := List.exists_mem_of_length_pos pos
          have := same _ (D.fits q (in_row.mp hq).1).1
          exact List.length_pos_of_mem (trim_mem (toW _ hq) (by unfold weight; omega))
        by_cases a : 0 < cnt P 1
        · have := aux U 1 (fun _ => D.first) a; omega
        · have := aux V 2 (fun _ => D.second) (by omega); omega
      obtain ⟨x,hx,y,hy,ne',rfl⟩ := small
      have := same x hx
      have := same y hy
      have lt : (half p x-half p y).natAbs < (x-y).natAbs := by unfold half; omega
      have recB := ih _ lt (D.halve same ne) (by simpa using len)
        ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,_,List.mem_map.mpr ⟨y,hy,rfl⟩,
          by unfold half; omega,rfl⟩
      rw [List.length_map] at recB
      exact recB.mono (trim_le p U) (trim_le p V)
    · by_cases c : m = 7 ∨ Critical m (Total B) U.length (cnt P 1) ∨
          Critical m (Total B) V.length (cnt P 2)
      · exact step st D len h z c
      · rw [← len] at c ⊢
        exact D.quiet stB (fun e => c (.inl e)) (fun e => c (.inr (.inl e)))
          (fun e => c (.inr (.inr e)))

theorem next_size {m : Nat} (hm : 4 ≤ m) (st : StrengthenedBelow m)
    (step : SplitStep m) : StrengthenedBelow (m+1) := by
  intro B U V nb nu nv ru rv lt pos ne P np fits
  by_cases h : B.length < m
  · exact st B U V nb nu nv ru rv h pos ne P np fits
  have len : B.length = m := by omega
  have D : Data B U V P := ⟨nb,nu,nv,ru,rv,pos,ne,np,fits⟩
  have pair : ∃ x ∈ B, ∃ y ∈ B, x ≠ y := by
    cases B with
    | nil => simp at pos
    | cons x xs =>
      obtain ⟨y,hy⟩ := List.exists_mem_of_length_pos (l := xs) (by simp at len; omega)
      exact ⟨x,by simp,y,by simp [hy],fun e => (List.nodup_cons.mp nb).1 (e ▸ hy)⟩
  obtain ⟨x,hx,y,hy,e⟩ := pair
  rw [len]
  exact descend m hm st step _ D len ⟨x,hx,y,hy,e,rfl⟩

theorem induction_bound (n : Nat) (steps : ∀ m, 4 ≤ m → m < n → SplitStep m) :
    StrengthenedBelow n := by
  induction n with
  | zero => exact shorter (by decide) base_four
  | succ n ih =>
    by_cases h : 4 ≤ n
    · exact next_size h (ih fun m a b => steps m a (by omega)) (steps n h (by omega))
    · exact shorter (by omega) base_four

theorem maximum_of_split (n : Nat) (hn : 1 ≤ n)
    (steps : ∀ m, 4 ≤ m → m < n → SplitStep m) : Maximum n (target n) :=
  maximum_of_strengthened n (induction_bound n steps) hn

end Green24
