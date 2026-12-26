module
public import JDefs
@[expose] public section
/-!
Adding one missing edge inside the core preserves the live set.
A degree-two endpoint becomes a degree-three endpoint, providing a
reverse estimate. The number of high vertices increases by at most two.
-/
namespace Joint.Density
open KS KSRandom KSDouble Pin Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {s : Board n} {i j : Fin n} {δ a p : ℝ}

def adj (s : Board n) (i : Fin n) := univ.filter (core (U.net s) i)
def hi (s : Board n) := highV (U.net s)
def src (s : Board n) (i j : Fin n) :=
  i ∈ W s ∧ i ∉ hi s ∧ j ∈ W s ∧ i ≠ j ∧ j ∉ adj s i
def dst (s : Board n) (i j : Fin n) :=
  i ∈ hi s ∧ (adj s i).card = 3 ∧ j ∈ adj s i

theorem mem_hi : i ∈ hi s ↔ i ∈ W s ∧ 3 ≤ (adj s i).card := by
  simp [hi,highV,W,adj]

theorem mem_adj : j ∈ adj s i ↔ U.net s i j ∧ i ∈ W s ∧ j ∈ W s := by
  unfold adj
  rw [core_inside (U.sym s) (L:=W s) rfl]
  simp [Inside]

theorem degree_two (live : i ∈ W s) (low : i ∉ hi s) : (adj s i).card = 2 := by
  have lt : (adj s i).card < 3 := lt_of_not_ge fun h => low (mem_hi.mpr ⟨live,h⟩)
  obtain ⟨x,hx,y,hy,ne,ex,ey⟩ := core_min (U.sym s) rfl i live
  change x ∈ W s at hx
  change y ∈ W s at hy
  have sub : ({x,y} : Finset _) ⊆ adj s i := by
    simp [insert_subset_iff,mem_adj,live,hx,hy,ex,ey]
  have t := card_le_card sub
  rw [card_pair ne] at t
  omega

theorem add (h : src s i j) :
    let u := insert (U.key i j) s
    W u = W s ∧ dst u i j ∧ (hi u).card ≤ (hi s).card + 2 := by
  obtain ⟨l,q,r,ne,no⟩ := h
  let u := insert (U.key i j) s
  have w : W u = W s := by
    apply Pin.add_edge
    rcases ne.lt_or_gt with lt|lt
    · rw [U.key,min_eq_left lt.le,max_eq_right lt.le]
      exact ⟨lt,l,r⟩
    rw [U.key,min_eq_right lt.le,max_eq_left lt.le]
    exact ⟨lt,r,l⟩
  have ad : adj u i = insert j (adj s i) := by
    ext k
    rw [mem_adj,mem_insert,mem_adj,w]
    by_cases e : k = j
    · subst k; simp [u,U.net,l,r,ne]
    have m : U.key i k ≠ U.key i j := by
      rw [Ne,URect.key_eq]
      tauto
    simp [u,U.net,m,e]
  have count : (adj u i).card = 3 := by
    rw [ad,card_insert_of_notMem no,degree_two l q]
  refine ⟨w,⟨mem_hi.mpr ⟨w ▸ l,count.ge⟩,count,ad ▸ mem_insert_self _ _⟩,?_⟩
  have sub : hi u ⊆ insert i (insert j (hi s)) := by
    intro k hk
    rw [mem_insert,mem_insert]
    by_cases a : k = i
    · exact .inl a
    by_cases b : k = j
    · exact .inr (.inl b)
    have e : adj u k = adj s k := by
      ext v
      have m : U.key k v ≠ U.key i j := by
        rw [Ne,URect.key_eq]; tauto
      rw [mem_adj,mem_adj,w]
      simp [U.net,u,m]
    rw [mem_hi,e,w] at hk
    exact .inr (.inr (mem_hi.mpr hk))
  have x := card_le_card sub
  have y := card_insert_le i (insert j (hi s))
  have z := card_insert_le j (hi s)
  change (hi u).card ≤ _
  omega

def loss (δ a : ℝ) (s : Board n) : ℝ :=
  if δ*n ≤ (W s).card then max (a*n - (hi s).card) 0 else 0

theorem nonneg (s : Board n) : 0 ≤ loss δ a s := by
  unfold loss; split
  · exact le_max_right _ _
  exact le_rfl

private theorem one_edge (hp : 0 ≤ p) (hq : p ≤ 1) (i j : Fin n) :
    p*avg p (fun s => ind (src s i j)*loss δ a s - 2) ≤
    avg p (fun s => ind (dst s i j)*loss δ a s) := by
  let e := U.key i j
  rw [← avg_mul,← resample p {e} (fun s => ind (dst s i j)*loss δ a s)]
  apply avg_mono hp hq
  intro s
  conv_lhs => rw [← KSLocal.avg_edge p e,← avg_mul_right]
  apply avg_mono hp hq
  intro t
  have nn : 0 ≤ ind (dst (mix {e} s t) i j)*loss δ a (mix {e} s t) :=
    mul_nonneg (ind_bounds _).1 (nonneg _)
  by_cases b : e ∈ t
  · rw [ind_yes b,one_mul]
    by_cases h : src s i j
    · have eq : mix {e} s t = insert e s := by
        ext k; by_cases v : k = e <;> simp [v,b]
      obtain ⟨w,d,k⟩ := add h
      rw [eq,ind_yes h,ind_yes d,one_mul,one_mul]
      unfold loss
      rw [w]
      split
      · have q : ((hi (insert e s)).card : ℝ) ≤ (hi s).card + 2 := by exact_mod_cast k
        exact sub_le_iff_le_add.mpr (max_le
          (by linarith [le_max_left (a*n-((hi (insert e s)).card : ℝ)) 0])
          (by positivity))
      norm_num
    rw [ind_no h,zero_mul]
    exact le_trans (by norm_num) nn
  rw [ind_no b,zero_mul]
  exact nn

theorem resampling (hp : 0 ≤ p) (hq : p ≤ 1) :
    p*avg p (fun s : Board n => ∑ i, ∑ j, (ind (src s i j)*loss δ a s - 2)) ≤
    avg p (fun s : Board n => ∑ i, ∑ j, ind (dst s i j)*loss δ a s) := by
  simp only [avg_sum,mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => one_edge hp hq i j
end
end Joint.Density
