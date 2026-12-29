module

public import Myers.WordFlip

@[expose] public section

/-! Reflection sends each legal insertion choice to a legal choice in
the reflected branch. The rank interval reverses endpoints. -/
namespace Myers.Word.Mirror

variable {n x r : ℕ} {q a : List ℕ}

theorem extra_bounds (ha : Bounded (n+1) a) (hr : r ≤ n) :
    below (gap n r) (a.map (gap n)) + upto r a = a.length ∧
    upto (gap n r) (a.map (gap n)) + below r a = a.length ∧
    below r a ≤ upto r a := by
  induction a with
  | nil => exact ⟨rfl,rfl,le_rfl⟩
  | cons y a ih =>
    have hy := ha.head
    specialize ih ha.tail
    simp only [below, upto, List.map_cons, List.countP_cons, List.length_cons, decide_eq_true_eq,
      gap] at *
    rcases lt_trichotomy y r with h|h|h
    · simp [-List.countP_map,h,h.le,show ¬ n-y < n-r by omega,show ¬ n-y ≤ n-r by omega]
      omega
    · subst y
      simp [-List.countP_map,lt_self_iff_false]
      omega
    · simp [-List.countP_map,h.not_gt,h.not_ge,show n-y < n-r by omega,show n-y ≤ n-r by omega]
      omega

theorem reflected_insert (hq : Bounded n q) (hx : x ≤ n) (i : ℕ) :
    (((q.map (pt n)).map (raise (gap n x))).insertIdx i (gap n x)) =
    (((q.map (raise x)).insertIdx i x).map (pt (n+1))) := by
  rw [List.map_insertIdx, List.map_map, List.map_map]
  suffices he : q.map (raise (gap n x) ∘ pt n) = q.map (pt (n+1) ∘ raise x) by
    rw [he]; rfl
  refine List.map_congr_left fun y hy => ?_
  have := hq y hy
  simp only [Function.comp_apply, raise, gap, pt]
  by_cases h : x ≤ y
  · simp only [h,show ¬n-x ≤ n-1-y by omega,↓reduceIte]
    omega
  · simp only [h,show n-x ≤ n-1-y by omega,↓reduceIte]
    omega

theorem bounded_insert (hq : Bounded n q) (hx : x ≤ n) (i : ℕ) :
    Bounded (n+1) ((q.map (raise x)).insertIdx i x) := by
  intro z hz
  rcases List.eq_or_mem_of_mem_insertIdx hz with rfl|h
  · omega
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  have := hq y hy
  unfold raise
  split <;> omega

theorem nodup_insert (hd : q.Nodup) (i x : ℕ) :
    ((q.map (raise x)).insertIdx i x).Nodup := by
  have hr : (q.map (raise x)).Nodup := hd.map (by
    intro y z he
    unfold raise at he
    split_ifs at he <;> omega)
  have hm : x ∉ q.map (raise x) := by
    intro h
    obtain ⟨y,_,he⟩ := List.mem_map.mp h
    unfold raise at he
    split at he <;> omega
  generalize q.map (raise x) = l at *
  clear hd
  induction l generalizing i with
  | nil => cases i <;> simp
  | cons y l ih =>
    cases i with
    | zero => simpa using List.nodup_cons.mpr ⟨hm,hr⟩
    | succ i =>
      rw [List.insertIdx_succ_cons, List.nodup_cons]
      rw [List.nodup_cons] at hr
      simp only [List.mem_cons, not_or] at hm
      refine ⟨fun h => ?_, ih (i := i) hr.2 hm.2⟩
      exact (List.eq_or_mem_of_mem_insertIdx h).elim (fun h => hm.1 h.symm) hr.1

theorem all_each (f : ℕ → Bool) (i m : ℕ) (h : ∀ x, i ≤ x → x < i+m → f x = true) :
    each f m i = true := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [each, Bool.and_eq_true]
    exact ⟨h i le_rfl (by omega), ih _ (fun x hx hu => h x (by omega) (by omega))⟩

def Invariant (K : Check) : Prop :=
  ∀ p : List ℕ, Bounded p.length p → p.Nodup → K (p.map (pt p.length)) = true → K p = true

theorem reflect_visit (f : ℕ → ℕ) (hi target B gain : ℕ) {K : Check} (hK : Invariant K)
    {ss tt : Slots} (hslots : ∀ s ∈ ss, s.1 ≤ n ∧ s.2 ≤ n ∧ (s.1, gap n s.2) ∈ tt)
    (d i : ℕ) (ha : Bounded (n+1) a) (hq : Bounded q.length q) (hd : q.Nodup)
    (hl : q.length = n + a.length)
    (h : visit (live f hi target B gain) (finish f target B K)
      tt d (q.map (pt q.length)) i (a.map (gap n)) = true) :
    visit (live f hi target B gain) (finish f target B K) ss d q i a = true := by
  induction d generalizing q a i with
  | zero =>
    simp only [visit, live, finish, ← List.map_reverse, scores f hq.rev (List.nodup_reverse.mpr hd),
      Bool.or_eq_true] at h ⊢
    exact h.imp_right (Or.imp_right (hK q hq hd))
  | succ d ih =>
    simp only [visit, live, finish, ← List.map_reverse, scores f hq.rev (List.nodup_reverse.mpr hd),
      Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true] at h ⊢
    refine h.imp_right fun ⟨hf,hs⟩ => ⟨hf.imp_right (hK q hq hd),fun s hm => ?_⟩
    obtain ⟨hi',hr,hmem⟩ := hslots s hm
    refine (hs _ hmem).imp_right fun hc => ?_
    refine all_each _ _ _ fun x hx hu => ?_
    obtain ⟨h₁,h₂,h₃⟩ := extra_bounds ha hr
    have hx' : x ≤ q.length := by omega
    have he := each_true (y := gap q.length x) hc
      (by dsimp [gap] at *; omega) (by dsimp [gap] at *; omega)
    simp only [List.length_map, reflected_insert hq hx'] at he
    have hlen :
        ((q.map (raise x)).insertIdx (s.1+a.length) x).length = q.length+1 := by
      rw [List.length_insertIdx_of_le_length (by rw [List.length_map]; omega), List.length_map]
    refine ih _ (a := s.2::a) ?_ ?_ (nodup_insert hd _ _) ?_ ?_
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|h'
      · omega
      · exact ha _ h'
    · rw [hlen]
      exact bounded_insert hq hx' _
    · rw [hlen, List.length_cons]; omega
    · rw [hlen, List.map_cons]
      exact he

theorem level_invariant (h t N B : ℕ) {K : Check} (hK : Invariant K) :
    Invariant (level h t N B K) := by
  intro p hp hd hc
  unfold level check at *
  rw [List.length_map] at hc
  exact reflect_visit _ _ _ _ _ hK (fun _ hs => slot _ _ hp hs) _ _
    (a := []) (by simp [Bounded]) hp hd rfl hc

end Myers.Word.Mirror
