module
public import HY.StationaryCounts

@[expose] public section
noncomputable section
namespace HenningYeo.Prices.Stationary
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T e f A : Finset α} {E : Finset (Finset α)}
  {x u v : α} {m : α × α}

def next (T : Finset α) (m : α × α) := insert m.2 (T.erase m.1)
def side (T : Finset α) (x : α) := if x ∈ T then 1 else 0
def losses (E : Finset (Finset α)) (x : α) (m : α × α) :=
  (star E x).filter (fall m)
def gains (E : Finset (Finset α)) (x : α) (m : α × α) :=
  (star E x).filter (rise m)
def idx (T : Finset α) (F : Finset (Finset α)) := ∑ e ∈ F, mult T e
def charge (E : Finset (Finset α)) (T : Finset α) (x : α) (m : α × α) : ℤ :=
  moveCost (side T x) (profile E T x) (idx T (losses E x m)) (idx T (gains E x m))

theorem inverse (s : State V E T) (hm : m ∈ hops V E T x) :
    State V E (next T m) ∧ m.swap ∈ hops V E (next T m) x ∧
      next (next T m) m.swap = T ∧ side (next T m) x = side T x := by
  obtain ⟨ut,vt,ux,vx,hin⟩ := hop_mem hm
  obtain ⟨A,a,va⟩ := mem_incoming.mp hin
  have vu : m.2 ≠ m.1 := fun eq => vt (eq.symm ▸ ut)
  obtain ⟨opt,b,back⟩ := swap s.five s.opt a va vu
  have s' : State V E (next T m) := ⟨s.five,s.lin,s.bd,s.supp,opt⟩
  exact ⟨s',mk_hop s' b a.2.2.1 vu.symm vx ux,back,by simp [side,next,ux.symm,vx.symm]⟩

theorem loss_card (s : State V E T) (hm : m ∈ hops V E T x) :
    (losses E x m).card ≤ 1 := by
  have ux := (hop_mem hm).2.2.1
  refine card_le_one_iff.mpr fun {a b} ha hb => ?_
  obtain ⟨ha,ua,_⟩ := mem_filter.mp ha
  obtain ⟨hb,ub,_⟩ := mem_filter.mp hb
  obtain ⟨ha,xa⟩ := mem_filter.mp ha
  obtain ⟨hb,xb⟩ := mem_filter.mp hb
  exact common_edge_unique s.lin ha hb ux ua ub xa xb

theorem swap_loss : losses E x m.swap = gains E x m := by
  ext a
  simp [losses,gains,fall,rise,and_comm]

theorem swap_gain : gains E x m.swap = losses E x m := by
  ext a
  simp [losses,gains,fall,rise,and_comm]

theorem gain_card (s : State V E T) (hm : m ∈ hops V E T x) :
    (gains E x m).card ≤ 1 := by
  have := loss_card (inverse s hm).1 (inverse s hm).2.1
  rwa [swap_loss] at this

theorem mult_step (hm : m ∈ hops V E T x) (e : Finset α) :
    mult (next T m) e + (if m.1 ∈ e then 1 else 0) =
    mult T e + (if m.2 ∈ e then 1 else 0) := by
  obtain ⟨ut,vt,_⟩ := hop_mem hm
  have down : (e ∩ T.erase m.1).card + (if m.1 ∈ e then 1 else 0) = mult T e := by
    have eq : e ∩ T.erase m.1 = (e ∩ T).erase m.1 := by ext; simp [and_left_comm]
    rw [eq]
    split
    · rename_i ue; exact card_erase_add_one (mem_inter.mpr ⟨ue,ut⟩)
    · rename_i ue
      rw [erase_eq_of_notMem (fun h => ue (mem_inter.mp h).1),Nat.add_zero]
      rfl
  have up : mult (next T m) e = (e ∩ T.erase m.1).card + (if m.2 ∈ e then 1 else 0) := by
    unfold mult next
    by_cases ve : m.2 ∈ e
    · have eq : e ∩ insert m.2 (T.erase m.1) = insert m.2 (e ∩ T.erase m.1) := by
        ext y
        by_cases eq : y = m.2 <;> simp [eq,ve]
      rw [eq,card_insert_of_notMem (by simp [vt]),ite_eq_left ve]
    · have eq : e ∩ insert m.2 (T.erase m.1) = e ∩ T.erase m.1 := by
        ext y
        by_cases eq : y = m.2 <;> simp [eq,ve]
      rw [eq,ite_eq_right ve,Nat.add_zero]
  omega

theorem loss_step (hm : m ∈ hops V E T x) (d : fall m e) :
    mult (next T m) e = mult T e - 1 := by
  have eq := mult_step hm e
  rw [ite_eq_left d.1,ite_eq_right d.2] at eq
  omega

theorem gain_step (hm : m ∈ hops V E T x) (d : rise m e) :
    mult (next T m) e = mult T e + 1 := by
  have eq := mult_step hm e
  rw [ite_eq_right d.1,ite_eq_left d.2] at eq
  omega

theorem collapse {β : Type*} [AddCommMonoid β] {F : Finset (Finset α)}
    (size : F.card ≤ 1) (T : Finset α) (g : ℕ → β) (z : g 0 = 0) :
    (∑ a ∈ F, g (mult T a)) = g (idx T F) := by
  rcases Nat.eq_zero_or_pos F.card with eq | pos
  · simp [card_eq_zero.mp eq,idx,z]
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show F.card = 1 by omega)
  simp [idx]

def inc (k : ℕ) := if k = 0 then 0 else k+1

theorem profile_update (s : State V E T) (hm : m ∈ hops V E T x) :
    profile E (next T m) x =
    nextProfile (profile E T x) (idx T (losses E x m)) (idx T (gains E x m)) := by
  have point : ∀ e ∈ star E x,
      unitAt (mult (next T m) e) +
        (if fall m e then unitAt (mult T e) else 0) +
        (if rise m e then unitAt (mult T e) else 0) =
      unitAt (mult T e) +
        (if fall m e then unitAt (mult T e - 1) else 0) +
        (if rise m e then unitAt (inc (mult T e)) else 0) := by
    intro e he
    have step := mult_step hm e
    have pos := (label_iff.mp (mult_label s.five s.opt (mem_filter.mp he).1)).1
    by_cases d : fall m e
    · have r : ¬rise m e := fun r => r.1 d.1
      simp [loss_step hm d,d,r,Nat.add_comm]
    by_cases r : rise m e
    · have ne : mult T e ≠ 0 := by omega
      simp [gain_step hm r,d,r,inc,ne,Nat.add_comm]
    have eq : mult (next T m) e = mult T e := by
      unfold rise at r
      unfold fall at d
      split_ifs at step <;> first | omega | tauto
    simp [eq,d,r]
  have eq := sum_congr rfl point
  simp only [sum_add_distrib,← sum_filter] at eq
  have z : unitAt 0 = 0 := rfl
  erw [collapse (loss_card s hm) T unitAt z,collapse (gain_card s hm) T unitAt z,
    collapse (loss_card s hm) T (fun j => unitAt (j-1)) rfl,
    collapse (gain_card s hm) T (fun j => unitAt (inc j)) rfl] at eq
  change profile E (next T m) x + unitAt (idx T (losses E x m)) +
      unitAt (idx T (gains E x m)) = profile E T x + unitAt (idx T (losses E x m) - 1) +
      unitAt (inc (idx T (gains E x m))) at eq
  unfold nextProfile
  unfold inc at eq
  omega

theorem reverse_down (s : State V E T) (hm : m ∈ hops V E T x) :
    idx (next T m) (losses E x m.swap) = inc (idx T (gains E x m)) := by
  rw [swap_loss,← collapse (gain_card s hm) T inc rfl]
  exact sum_congr rfl fun e he => by
    obtain ⟨he,r⟩ := mem_filter.mp he
    have pos := (label_iff.mp (mult_label s.five s.opt (mem_filter.mp he).1)).1
    rw [gain_step hm r,inc,ite_eq_right (by omega)]

theorem reverse_up (s : State V E T) (hm : m ∈ hops V E T x) :
    idx (next T m) (gains E x m.swap) = idx T (losses E x m) - 1 := by
  rw [swap_gain,← collapse (loss_card s hm) T (fun j => j-1) rfl]
  exact sum_congr rfl fun e he => loss_step hm (mem_filter.mp he).2

theorem idx_witness {F : Finset (Finset α)} (size : F.card ≤ 1)
    (ne : idx T F ≠ 0) : ∃ e ∈ F, idx T F = mult T e := by
  rcases Nat.eq_zero_or_pos F.card with eq | pos
  · simp [card_eq_zero.mp eq,idx] at ne
  obtain ⟨e,rfl⟩ := card_eq_one.mp (show F.card = 1 by omega)
  exact ⟨e,mem_singleton_self _,by simp [idx]⟩

theorem idx_active (s : State V E T) (hx : x ∈ V) {F : Finset (Finset α)}
    (sub : F ⊆ star E x) (size : F.card ≤ 1) :
    idx T F ∈ 0 :: active (profile E T x) := by
  by_cases ne : idx T F = 0
  · rw [ne]; simp
  obtain ⟨e,he,eq⟩ := idx_witness size ne
  have lab := mult_label s.five s.opt (mem_filter.mp (sub he)).1
  rw [eq,List.mem_cons,active_iff,(s.spec hx).2.2 _ lab]
  exact Or.inr ⟨lab,card_pos.mpr ⟨e,mem_filter.mpr ⟨sub he,rfl⟩⟩⟩

theorem side_mem (T : Finset α) (x : α) : side T x ∈ [0,1] := by
  unfold side
  split <;> simp

set_option maxRecDepth 8192 in
theorem move_zero : ∀ s ∈ [0,1], ∀ b ∈ profiles, downPrice s b 0 = 0 ∧ upPrice s b 0 = 0 ∧
    ∀ j ∈ 0 :: labels, bothPrice s b j 0 = 0 ∧ bothPrice s b 0 j = 0 := by decide +kernel

theorem rev_nonneg (s : State V E T) (hx : x ∈ V) (hm : m ∈ hops V E T x) :
    0 ≤ charge E T x m + charge E (next T m) x m.swap := by
  obtain ⟨s',_,_,same⟩ := inverse s hm
  have bs := (s.spec hx).1
  let i := idx T (losses E x m)
  let k := idx T (gains E x m)
  have il : i ∈ 0 :: active (profile E T x) := idx_active s hx (filter_subset _ _) (loss_card s hm)
  have kl : k ∈ 0 :: active (profile E T x) := idx_active s hx (filter_subset _ _) (gain_card s hm)
  have ine : i ≠ 1 := by
    intro eq
    obtain ⟨e,he,hj⟩ := idx_witness (loss_card s hm) (T := T) (by change i ≠ 0; omega)
    obtain ⟨he,d⟩ := mem_filter.mp he
    have big := (mem_filter.mp (fall_eligible (mem_filter.mp he).1 hm d)).2
    change i = mult T e at hj
    omega
  have kb : k < 4 + side T x := by
    by_cases kz : k = 0
    · omega
    obtain ⟨e,he,eq⟩ := idx_witness (gain_card s hm) kz
    obtain ⟨he,r⟩ := mem_filter.mp he
    have lab := label_iff.mp (mult_label s'.five s'.opt (mem_filter.mp he).1)
    rw [gain_step hm r] at lab
    change k = mult T e at eq
    by_cases xt : x ∈ T
    · rw [side,ite_eq_left xt]; omega
    have nz : mult (next T m) e ≠ 5 := by
      intro eq5
      have adm := (s'.adm hx).2
      rw [show (if x ∈ next T m then 1 else 0) = 0 by
        change side (next T m) x = 0; rw [same,side,ite_eq_right xt],
        ite_eq_right (by decide : (0:ℕ) ≠ 1),(s'.spec hx).2.2 5 (by decide)] at adm
      have pos := card_pos.mpr (show ((star E x).filter (fun a => mult (next T m) a = 5)).Nonempty
        from ⟨e,mem_filter.mpr ⟨he,eq5⟩⟩)
      omega
    rw [gain_step hm r] at nz
    omega
  unfold charge
  rw [same,reverse_down s hm,reverse_up s hm,profile_update s hm]
  by_cases z : i = 0 ∧ k = 0
  · obtain ⟨z₁,z₂⟩ := z
    change 0 ≤ moveCost (side T x) (profile E T x) i k +
      moveCost (side T x) (nextProfile (profile E T x) i k) (inc k) (i-1)
    rw [z₁,z₂]
    have ⟨d,u,b⟩ := move_zero _ (side_mem T x) _ bs
    have n : nextProfile (profile E T x) 0 0 = profile E T x := by simp [nextProfile,unitAt]
    rw [n]
    simp [moveCost,inc,d,u,(b 0 (by simp)).1]
  apply move_check _ (side_mem T x) _ bs (s.adm hx) _ il ine _ kl kb
  · intro eq
    have iz : i ≠ 0 := fun h => z ⟨h,eq ▸ h⟩
    obtain ⟨e,he,ei⟩ := idx_witness (loss_card s hm) iz
    obtain ⟨f,hf,fk⟩ := idx_witness (gain_card s hm) (show k ≠ 0 by omega)
    obtain ⟨he,d⟩ := mem_filter.mp he
    obtain ⟨hf,r⟩ := mem_filter.mp hf
    change i = mult T e at ei
    rw [ei,(s.spec hx).2.2 _ (mult_label s.five s.opt (mem_filter.mp he).1)]
    have eq' : mult T f = mult T e := fk.symm.trans (eq.symm.trans ei)
    exact one_lt_card.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩,f,mem_filter.mpr ⟨hf,eq'⟩,
      fun ef => r.1 (ef ▸ d.1)⟩
  · intro one
    have a := (s'.adm hx).2
    change (if side (next T m) x = 1 then _ else _) at a
    rw [same,ite_eq_left one,profile_update s hm] at a
    exact a

end HenningYeo.Prices.Stationary
