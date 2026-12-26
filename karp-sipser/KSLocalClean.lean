module

public import KSLocalProtect
public import KSStability
public import KSApprox

@[expose] public section

namespace KSLocal
open KS KSWarning KSExposure Finset KSRandom Topology
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {K d : ℕ} {p : ℝ}
local notation "Graph" => Finset (V × V)
local notation "N" => (Fintype.card V : ℝ)

def star (i : V) := (univ : Graph).filter fun e => e.1 = i ∨ e.2 = i

@[simp] theorem mem_star {i : V} {e : V × V} :
    e ∈ star i ↔ e.1 = i ∨ e.2 = i := by simp [star]

theorem drop_star (i : V) (s : Graph) : net (s \ star i) = drop (net s) i := by
  funext j k
  simp [net,drop,not_or]

@[simp] theorem drop_mix (i : V) (s t : Graph) :
    drop (net (mix (star i) s t)) i = drop (net s) i := by
  rw [← drop_star, ← drop_star]
  congr 1
  ext e
  by_cases h : e ∈ star i <;> simp only [mem_sdiff,mem_mix,h] <;> simp

@[simp] theorem adj_mix (i j : V) (s t : Graph) :
    adj (net (mix (star i) s t)) i j ↔ adj (net t) i j := by
  simp [adj,net]

@[simp] theorem neigh_mix (i : V) (s t : Graph) :
    neigh (net (mix (star i) s t)) i = neigh (net t) i := by
  ext
  simp

theorem avg_edge (p : ℝ) (v : V × V) :
    avg p (fun s => ind (v ∈ s)) = p := by
  simpa [KSAttachment.cylinder] using avg_cyl p {v} ∅ (by simp)

theorem avg_pair (p : ℝ) (a b : V × V) (ne : a ≠ b) :
    avg p (fun s => ind (a ∈ s ∧ b ∈ s)) = p^2 := by
  simpa [KSAttachment.cylinder,ne,insert_subset_iff] using avg_cyl p {a,b} ∅ (by simp)

omit [Fintype V] in
theorem adj_le (s : Graph) (i j : V) :
    ind (adj (net s) i j) ≤ ind ((i,j) ∈ s) + ind ((j,i) ∈ s) := by
  unfold adj net ind
  split_ifs <;> norm_num
  grind

theorem avg_adj (hp : 0 ≤ p) (hq : p ≤ 1) (i j : V) :
    avg p (fun s => ind (adj (net s) i j)) ≤ 2*p := by
  refine (avg_mono hp hq (fun s => adj_le s i j)).trans ?_
  rw [avg_add,avg_edge,avg_edge]
  exact le_of_eq (two_mul p).symm

omit [Fintype V] in
theorem pair_adj_le (s : Graph) (i j k : V) :
    ind (adj (net s) i j ∧ adj (net s) i k) ≤
      (ind ((i,j) ∈ s ∧ (i,k) ∈ s) + ind ((i,j) ∈ s ∧ (k,i) ∈ s)) +
      (ind ((j,i) ∈ s ∧ (i,k) ∈ s) + ind ((j,i) ∈ s ∧ (k,i) ∈ s)) := by
  have nz (P : Prop) := (ind_bounds P).1
  apply le_trans (b := (ind ((i,j) ∈ s) + ind ((j,i) ∈ s)) *
      (ind ((i,k) ∈ s) + ind ((k,i) ∈ s)))
  · have mul (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
      by_cases a : P <;> by_cases b : Q <;> simp [ind,a,b]
    rw [mul]
    exact mul_le_mul (adj_le s i j) (adj_le s i k) (nz _) (add_nonneg (nz _) (nz _))
  have mul (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
    by_cases a : P <;> by_cases b : Q <;> simp [ind,a,b]
  simp only [mul]
  exact le_of_eq (by ring)

theorem avg_pair_adj (hp : 0 ≤ p) (hq : p ≤ 1) (i j k : V) (ne : k ≠ j) :
    avg p (fun s => ind (adj (net s) i j ∧ adj (net s) i k)) ≤ 4*p^2 := by
  refine (avg_mono hp hq (fun s => pair_adj_le s i j k)).trans ?_
  rw [avg_add,avg_add,avg_add,avg_pair _ _ _ (by grind),avg_pair _ _ _ (by grind),
    avg_pair _ _ _ (by grind),avg_pair _ _ _ (by grind)]
  linarith

theorem avg_degree (hp : 0 ≤ p) (hq : p ≤ 1) (i : V) :
    avg p (fun s => (neigh (net s) i).card : Graph → ℝ) ≤ N * (2*p) := by
  have eq (s : Graph) : ((neigh (net s) i).card : ℝ) =
      ∑ j, ind (adj (net s) i j) := by
    classical
    simp [neigh,ind]
  simp_rw [eq]
  rw [avg_sum]
  refine (sum_le_sum (fun j _ => avg_adj hp hq i j)).trans ?_
  simp

theorem avg_high (hp : 0 ≤ p) (hq : p ≤ 1) (i : V) (hk : 0 < K) :
    avg p (fun s => ind (¬(neigh (net s) i).card ≤ K)) ≤ N * (2*p) / K := by
  have hk' : (0:ℝ) < K := by exact_mod_cast hk
  rw [le_div_iff₀ hk', ← avg_mul_right]
  refine le_trans (avg_mono hp hq ?_) (avg_degree hp hq i)
  intro s
  by_cases h : (neigh (net s) i).card ≤ K
  · simp [ind,h]
  rw [ind_yes h,one_mul]
  exact Nat.cast_le.mpr (le_of_not_ge h)


def bad (K d : ℕ) (E : V → V → Prop) (i : V) := ind (¬ clean K d E i)

def zones (K d : ℕ) (E : V → V → Prop) (j : V) :=
  (ball (cap E (K+d)) d j).erase j

def failures (K d : ℕ) (i : V) (s t : Graph) :=
  (∑ j, ind (adj (net t) i j) * bad K d (net s) j) +
  ∑ j, ∑ k ∈ zones K d (drop (net s) i) j, ind (adj (net t) i j ∧ adj (net t) i k)

theorem bad_step (K d : ℕ) (i : V) (s t : Graph) :
    bad K (d+1) (net (mix (star i) s t)) i ≤
    ind (¬(neigh (net t) i).card ≤ K) + ind ((i,i) ∈ t) + failures K d i s t := by
  let E := net (mix (star i) s t)
  have one : ∀ j, 0 ≤ ind (adj (net t) i j) * bad K d (net s) j :=
    fun _ => mul_nonneg (ind_bounds _).1 (ind_bounds _).1
  have two : ∀ j, 0 ≤ ∑ k ∈ zones K d (drop (net s) i) j,
      ind (adj (net t) i j ∧ adj (net t) i k) :=
    fun _ => sum_nonneg fun _ _ => (ind_bounds _).1
  have nn := (ind_bounds (¬(neigh (net t) i).card ≤ K)).1
  have ll := (ind_bounds ((i,i) ∈ t)).1
  have ss := sum_nonneg (s := (univ : Finset V)) (fun j _ => one j)
  have tt := sum_nonneg (s := (univ : Finset V)) (fun j _ => two j)
  unfold bad
  by_cases h : clean K (d+1) E i
  · rw [ind_no (not_not.mpr h)]
    exact add_nonneg (add_nonneg nn ll) (add_nonneg ss tt)
  rw [ind_yes h]
  by_cases hi : (neigh (net t) i).card ≤ K
  swap
  · rw [ind_yes hi]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right ll) (add_nonneg ss tt)
  by_cases lo : (i,i) ∈ t
  · rw [ind_yes lo]
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left nn) (add_nonneg ss tt)
  refine le_add_of_nonneg_of_le (add_nonneg nn ll) ?_
  unfold failures
  by_cases child : ∀ j, adj (net t) i j → clean K d (drop (net s) i) j
  swap
  · push Not at child
    obtain ⟨j,aj,hj⟩ := child
    have nj : ¬ clean K d (net s) j := fun cl => hj (clean_mono (fun _ _ e => e.1) cl)
    have e := single_le_sum (s := univ) (fun j _ => one j) (mem_univ j)
    rw [ind_yes aj,bad,ind_yes nj,one_mul] at e
    exact le_add_of_le_of_nonneg e tt
  have fail : ¬∀ j, adj (net t) i j → ∀ k, adj (net t) i k →
      near (drop (net s) i) d j k → j = k := by
    intro sep
    apply h
    simp only [E,clean,neigh_mix,adj_mix,drop_mix]
    exact ⟨hi,by simpa [net] using lo,child,sep⟩
  push Not at fail
  obtain ⟨j,aj,k,ak,n,ne⟩ := fail
  have hk : k ∈ zones K d (drop (net s) i) j :=
    mem_erase.mpr ⟨ne.symm,mem_ball.mpr (near_cap (clean_bounded (child j aj)) n)⟩
  have win := single_le_sum (f := fun k => ind (adj (net t) i j ∧ adj (net t) i k))
    (fun _ _ => (ind_bounds _).1) hk
  rw [ind_yes ⟨aj,ak⟩] at win
  exact le_add_of_nonneg_of_le ss
    (win.trans (single_le_sum (s := univ) (fun j _ => two j) (mem_univ j)))

theorem failures_avg (hp : 0 ≤ p) (hq : p ≤ 1) (K d : ℕ) (i : V) (s : Graph) :
    avg p (fun t => failures K d i s t) ≤
      (∑ j, 2*p*bad K d (net s) j) + N * (volume K d * (4*p^2)) := by
  unfold failures
  rw [avg_add, avg_sum, avg_sum]
  apply add_le_add
  · apply sum_le_sum
    intro j _
    rw [avg_mul_right]
    exact mul_le_mul_of_nonneg_right (avg_adj hp hq i j) (ind_bounds _).1
  · have each (j : V) :
        avg p (fun t => ∑ k ∈ zones K d (drop (net s) i) j, ind (adj (net t) i j ∧ adj (net t) i k))
        ≤ volume K d * (4*p^2) := by
      rw [avg_sum]
      refine (sum_le_sum (fun k hk => avg_pair_adj hp hq i j k (mem_erase.mp hk).1)).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((card_le_card (erase_subset _ _)).trans (cap_card _ _ _ _))) (by positivity)
    refine (sum_le_sum (fun j _ => each j)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ]

theorem bad_step_avg (hp : 0 ≤ p) (hq : p ≤ 1) (hk : 0 < K) (i : V) {a : ℝ}
    (ih : ∀ j : V, avg p (fun s => bad K d (net s) j) ≤ a) :
    avg p (fun s => bad K (d+1) (net s) i) ≤
      N * (2*p) / K + p + (N * (2*p*a) + N * (volume K d * (4*p^2))) := by
  rw [← resample p (star i)]
  have lim (s : Graph) := (avg_mono hp hq (bad_step K d i s))
  have est (s : Graph) : avg p (fun t => bad K (d+1) (net (mix (star i) s t)) i) ≤
      N * (2*p) / K + p + ((∑ j, 2*p*bad K d (net s) j) + N * (volume K d * (4*p^2))) := by
    refine (lim s).trans ?_
    rw [avg_add,avg_add,avg_edge]
    exact add_le_add (add_le_add (avg_high hp hq i hk) le_rfl) (failures_avg hp hq _ _ _ _)
  refine (avg_mono hp hq est).trans ?_
  simp only [avg_add,avg_const,avg_sum]
  simp_rw [avg_mul]
  refine add_le_add le_rfl (add_le_add ?_ le_rfl)
  refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (show 0 ≤ 2*p by positivity))).trans ?_
  rw [sum_const,nsmul_eq_mul,card_univ]

open Filter KSApprox
variable {ε c : ℝ}

theorem eventually_clean (hc : 0 ≤ c) (d : ℕ) (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      avg (c/n) (fun s => bad K d (net s) i) ≤ ε := by
  induction d generalizing ε with
  | zero =>
    filter_upwards [eventually_gt_atTop 0,(tendsto_rate (2*c)).eventually (gt_mem_nhds he)]
      with K hk hK
    filter_upwards [eventually_valid c] with n hn
    intro i
    have pos : (0:ℝ) < n := by exact_mod_cast hn.1
    have hi := avg_high (div_nonneg hc pos.le) ((div_le_one pos).mpr hn.2) i hk
    rw [Fintype.card_fin,show (n:ℝ) * (2*(c/n)) = 2*c by field_simp] at hi
    exact hi.trans (le_of_lt hK)
  | succ d ih =>
    have a : 0 < 1+2*c := by positivity
    have he4 : 0 < ε/4 := by positivity
    filter_upwards [eventually_gt_atTop 0,(tendsto_rate (2*c)).eventually (gt_mem_nhds he4),
      ih (show 0 < ε/4/(1+2*c) by positivity)] with K hk hK hI
    filter_upwards [eventually_valid c,hI,(tendsto_rate c).eventually (gt_mem_nhds he4),
      (tendsto_rate (volume K d * (4*c^2))).eventually (gt_mem_nhds he4)] with n hn h he1 he2
    intro i
    have pos : (0:ℝ) < n := by exact_mod_cast hn.1
    have hi := bad_step_avg (div_nonneg hc pos.le) ((div_le_one pos).mpr hn.2) hk i h
    rw [Fintype.card_fin, show (n:ℝ)*(2*(c/n)) = 2*c by field_simp,
      show (n:ℝ)*(2*(c/n)*(ε/4/(1+2*c))) = 2*c*(ε/4/(1+2*c)) by field_simp,
      show (n:ℝ)*(volume K d * (4*(c/n)^2)) = volume K d * (4*c^2)/n by field_simp] at hi
    have ht : 2*c*(ε/4/(1+2*c)) ≤ ε/4 := by
      rw [← mul_div_assoc,div_le_iff₀ a]
      linarith
    change 2*c/K < ε/4 at hK
    change c/n < ε/4 at he1
    change volume K d * (4*c^2)/n < ε/4 at he2
    exact hi.trans (by linarith)

#print axioms eventually_clean
end
end KSLocal
