module
public import HY.Accounts

@[expose] public section
noncomputable section
namespace HenningYeo.Prices
open Finset Classical
variable {α : Type*} [DecidableEq α] {V T A : Finset α} {E : Finset (Finset α)}
  {x y : α}

theorem lift_eq (l : Linear E) (t : Minimum V E T) (a : Light E T x A)
    (ya : y ∈ A) (yt : y ∉ T) :
    profile E (insert y (T.erase x)) y = liftProfile (profile E T y) := by
  let U := insert y (T.erase x)
  have m : A ∈ star E y := mem_filter.mpr ⟨a.2.1,ya⟩
  have old := (private_iff a.1 a.2.2.1).mpr a.2.2.2.1
  have new : mult U A = 1 := by
    apply (private_iff (mem_insert_self ..) ya).mpr
    intro z hz za
    rcases mem_insert.mp hz with eq|hz
    · exact eq
    exact ((mem_erase.mp hz).1 (a.2.2.2.1 _ (mem_erase.mp hz).2 za)).elim
  have rest : (∑ e ∈ (star E y).erase A, unitAt (mult U e)) =
      (∑ e ∈ (star E y).erase A, unitAt (mult T e)) * 4 := by
    rw [sum_mul]
    refine sum_congr rfl fun e he => ?_
    obtain ⟨ne,he⟩ := mem_erase.mp he
    obtain ⟨he,ye⟩ := mem_filter.mp he
    have xe : x ∉ e := fun hx => ne (common_edge_unique l he a.2.1
      (fun eq : y = x => yt (eq.symm ▸ a.1)) ye ya hx a.2.2.1)
    have eq : e ∩ U = insert y (e ∩ T) := by
      ext z
      by_cases zy : z = y
      · subst z; simp [U,ye]
      by_cases zx : z = x
      · subst z; simp [xe,zy]
      simp [U,zy,zx]
    obtain ⟨z,hz,ze⟩ := t.2.1 e he
    have p : 0 < mult T e := card_pos.mpr ⟨z,mem_inter.mpr ⟨ze,hz⟩⟩
    have inc : mult U e = mult T e + 1 := by
      unfold mult
      rw [eq,card_insert_of_notMem (by simp [yt])]
    rw [inc,unitAt,unitAt,ite_eq_right (by omega),ite_eq_right (by omega),
      show mult T e + 1 - 1 = mult T e - 1 + 1 by omega,pow_succ]
  unfold profile encode
  rw [← add_sum_erase _ _ m,← add_sum_erase (star E y) (fun e => unitAt (mult T e)) m,
    old,new,rest]
  simp [liftProfile,unitAt,Nat.add_comm]

def arc (E : Finset (Finset α)) (T : Finset α) (x y : α) :=
  y ∉ T ∧ x ∈ incoming E T y

theorem reverse_arc (h : Five V E) (t : Minimum V E T) (a : arc E T x y) :
    Minimum V E (insert y (T.erase x)) ∧ arc E (insert y (T.erase x)) y x ∧
    insert x ((insert y (T.erase x)).erase y) = T := by
  obtain ⟨yt,m⟩ := a
  obtain ⟨A,b,ya⟩ := mem_incoming.mp m
  have ne : y ≠ x := fun eq => yt (eq.symm ▸ b.1)
  obtain ⟨t',b',back⟩ := swap h t b ya ne
  exact ⟨t',⟨by simp [ne.symm],mem_incoming.mpr ⟨A,b',b.2.2.1⟩⟩,back⟩

def depart (E : Finset (Finset α)) (T : Finset α) (x y : α) : ℤ :=
  swapPrice (profile E T x) + ((incoming E T y).card - 1 : ℤ) * reversalPrice (profile E T x)

def arrive (E : Finset (Finset α)) (T : Finset α) (x : α) : ℤ :=
  swapPrice (liftProfile (profile E T x)) + ((incoming E T x).card - 1 : ℤ) *
    reversalPrice (liftProfile (profile E T x))

theorem arc_sum (h : Five V E) (l : Linear E) (x y : α) :
    (∑ T ∈ minima V E, if arc E T x y then depart E T x y else 0) =
    ∑ T ∈ minima V E, if arc E T y x then arrive E T x else 0 := by
  rw [← sum_filter,← sum_filter]
  refine sum_bij (fun T _ => insert y (T.erase x)) ?_ ?_ ?_ ?_
  · intro T ht
    obtain ⟨m,a⟩ := mem_filter.mp ht
    obtain ⟨m',a',_⟩ := reverse_arc h (mem_minima.mp m) a
    exact mem_filter.mpr ⟨mem_minima.mpr m',a'⟩
  · intro T ht U hu eq
    obtain ⟨m,a⟩ := mem_filter.mp ht
    obtain ⟨n,b⟩ := mem_filter.mp hu
    exact (reverse_arc h (mem_minima.mp m) a).2.2.symm.trans
      ((congrArg (fun W : Finset α => insert x (W.erase y)) eq).trans
        (reverse_arc h (mem_minima.mp n) b).2.2)
  · intro U hu
    obtain ⟨m,a⟩ := mem_filter.mp hu
    obtain ⟨n,b,back⟩ := reverse_arc h (mem_minima.mp m) a
    exact ⟨_,mem_filter.mpr ⟨mem_minima.mpr n,b⟩,back⟩
  intro T ht
  obtain ⟨m,yt,a⟩ := mem_filter.mp ht
  obtain ⟨A,b,ya⟩ := mem_incoming.mp a
  have ne : y ≠ x := fun eq => yt (eq.symm ▸ b.1)
  obtain ⟨t',b',back⟩ := swap h (mem_minima.mp m) b ya ne
  have pr := lift_eq l t' b' b.2.2.1 (by simp [ne.symm])
  rw [back] at pr
  unfold depart arrive
  rw [pr,h_reverse h l (mem_minima.mp m) b ya ne]

end HenningYeo.Prices
