module

public import NearHalf.Uniform
public import NearHalf.Paths

@[expose] public section

/-! Antichain concentration. A chain carries only one hit. Above the cutoff
the binomial coefficient is small by a finite iteration of the adjacent ratio. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n k j m r t a : ℕ} {d p η : ℝ} {F : Family n}

def central (n : ℕ) := n.choose (n/2)

theorem central_pos (n : ℕ) : 0 < central n := Nat.choose_pos (by omega)

theorem adjacent_decay (hd : 0 < d) (hj : j+1 ≤ n)
    (h : (n:ℝ)+d*n ≤ 2*(j:ℝ)+1) :
    (1+d)*(n.choose (j+1) : ℝ) ≤ n.choose j := by
  have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n j)
  push_cast [Nat.cast_sub (by omega : j ≤ n)] at eq
  have le : (1+d)*((n:ℝ)-j) ≤ (j:ℝ)+1 := by
    have : 0 ≤ d*j := by positivity
    linarith
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < j+1 by positivity)
  rw [mul_assoc,eq,mul_left_comm]
  exact mul_le_mul_of_nonneg_left le (by positivity)

theorem iter_decay (hd : 0 < d) (hj : j ≤ n) (hm : m ≤ j)
    (h : (n:ℝ)+d*n+2*m ≤ 2*j) :
    (1+d)^m * (n.choose j : ℝ) ≤ n.choose (j-m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ] at h
    have eq : j-m = j-(m+1)+1 := by omega
    have step := adjacent_decay (n := n) (j := j-(m+1)) hd (by omega) (by
      rw [Nat.cast_sub (by omega),Nat.cast_succ]; linarith)
    rw [← eq] at step
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega) (by linarith))
      (by positivity)).trans step

theorem high_rank (hd : 0 < d) (he : 0 < η) (hm : 1/η ≤ 1+(m:ℝ)*d)
    (large : 2*(m:ℝ) < d*n) (hj : j ≤ n)
    (high : (1/2+d)*n < j) :
    (n.choose j : ℝ) ≤ (central n:ℝ)*η := by
  have le : m ≤ j := by
    exact_mod_cast (show (m:ℝ) ≤ j by linarith [Nat.cast_nonneg (α := ℝ) n])
  have e := iter_decay hd hj le (by linarith)
  have a := hm.trans (one_add_mul_le_pow (by linarith : -2 ≤ d) m)
  have b : (n.choose (j-m):ℝ) ≤ central n := by exact_mod_cast Nat.choose_le_middle _ n
  have c := (mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℝ) (n.choose j))).trans
    (e.trans b)
  rw [one_div,inv_mul_le_iff₀ he,mul_comm η] at c
  exact c

theorem chain_hit (ha : Antichain F) (hk : k ≤ n) (he : 0 < η)
    (tail : ∀ j ≤ n, k < j → (n.choose j : ℝ) ≤ (central n:ℝ)*η) :
    (F.card:ℝ) / central n ≤ density (closure F) k + η := by
  have pos : (0:ℝ) < central n := by exact_mod_cast central_pos n
  rw [div_le_iff₀ pos,mul_comm,← weight_mean,← path_mean _ hk]
  let s := (univ : Finset (Equiv.Perm (Fin n)))
  have hη : η = mean s (fun _ => η) := (mean_const univ_nonempty _).symm
  conv_rhs => rhs; rhs; rw [hη]
  rw [← mean_add,← mean_scale]
  apply mean_mono
  intro σ _
  have nn : 0 ≤ ind (closure F) (path σ k) := by unfold ind; split <;> norm_num
  rcases weight_cases ha σ with h|⟨j,hj,hit,h⟩
  · rw [h]; positivity
  rw [h]
  by_cases le : j ≤ k
  · have mem : path σ k ∈ closure F := in_closure.mpr ⟨_,hit,path_mono σ le⟩
    rw [ind,if_pos mem]
    apply le_trans (show (n.choose j:ℝ) ≤ central n by exact_mod_cast Nat.choose_le_middle _ _)
    nlinarith
  exact (tail _ hj (by omega)).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left nn) pos.le)

theorem antichain_lower (hd : 0 < d) (du : d ≤ 1/100)
    (he : 0 < η) (hm : 1/η ≤ 1+(m:ℝ)*d) (large : 2*((m+1:ℕ):ℝ) < d*n)
    (big : 1 ≤ η*d^2*n) (hn : 0 < n)
    (approx : K r t a * (2*d) ≤ η)
    (fit : t+r*a ≤ n) (ha : Antichain F)
    (best : size r t n (n/2) a ≤ F.card) :
    V r t a - 4*η ≤ μ (1/2+2*d) (closure F) := by
  have np : (0:ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_succ] at large
  let l := ⌊(1/2+d)*n⌋₊
  have fl : (l:ℝ) ≤ (1/2+d)*n := Nat.floor_le (by positivity)
  have le : l ≤ n := by
    exact_mod_cast (show (l:ℝ) ≤ n by linarith [mul_le_mul_of_nonneg_right du np.le])
  have tail (j) (hj : j ≤ n) (lt : l < j) := high_rank hd he hm
    (by linarith : 2*(m:ℝ) < d*n) hj ((Nat.floor_lt (by positivity)).mp lt)
  have c := chain_hit ha le he tail
  have b := chain_lower (by linarith : 0 < 1/2+2*d) (by linarith) hd hn big
    (closure_up F) le (by linarith)
  obtain ⟨C,hC⟩ := core_exists fit
  have shape : Shape r t a (omissions C a) := ⟨C,hC,rfl⟩
  have change' := block_change shape (show 0 < 1/2-2*d by linarith) (by linarith)
  rw [show 1/2-2*d-1/2 = -(2*d) by ring,abs_neg,abs_of_pos (by positivity : 0 < 2*d)] at change'
  have round : (n:ℝ) ≤ 2*((n/2:ℕ):ℝ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
  have low := chain_upper (show 0 < 1/2-2*d by linarith) (by linarith) hd hn big
    (block_up C a) (by omega : n/2 ≤ n) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have mid : density (omissions C a) (n/2) ≤ (F.card:ℝ) / central n := by
    rw [density_eq,central]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (count_layer (k := n/2) C hC).le.trans best
  linarith only [(abs_le.mp change').1,approx,low,mid,c,b]

def Greatest (r t : ℕ) (F : Family n) :=
  Intersecting r t F ∧ Antichain F ∧
    ∀ G : Family n, Intersecting r t G → Antichain G → G.card ≤ F.card

theorem greatest_exists (n r t : ℕ) (hr : 0 < r) : ∃ F : Family n, Greatest r t F := by
  classical
  let s := (univ : Finset (Family n)).filter fun G => Intersecting r t G ∧ Antichain G
  have empty : (∅ : Family n) ∈ s := by
    refine mem_filter.mpr ⟨mem_univ _,fun _ h => ?_,by simp [Antichain]⟩
    simpa using h ⟨0,hr⟩
  obtain ⟨F,hF,le⟩ := exists_max_image s card ⟨_,empty⟩
  obtain ⟨h,a⟩ := (mem_filter.mp hF).2
  exact ⟨F,h,a,fun G g b => le G (mem_filter.mpr ⟨mem_univ _,g,b⟩)⟩

theorem eventual_containment (hr : 4 ≤ r) (ht : 1 ≤ t) {I : Finset ℕ} (hi : Peaks r t I) :
    ∃ n₀ : ℕ, ∀ n > n₀, ∀ F : Family n, Greatest r t F →
      ∃ b ∈ I, ∃ C : PointSet n, C.card = t+r*b ∧ F ⊆ omissions C b := by
  obtain ⟨a,ha⟩ := hi.1
  let L := t+r*I.max' hi.1
  have fit (b) (hb : b ∈ I) : t+r*b ≤ L :=
    Nat.add_le_add_left (Nat.mul_le_mul_left r (le_max' _ _ hb)) _
  have ep : 0 < (9/20:ℝ)^L / 3 := by positivity
  obtain ⟨δ,hδ,H,stab⟩ := diagonal_stability (by omega : 3 ≤ r) ht hi ha ep
  obtain ⟨d,hd,du,dδ,approx⟩ := choose_width hδ (K r t a) (by unfold K; positivity)
  let η := δ/4
  have he : 0 < η := by unfold η; positivity
  obtain ⟨m,hm⟩ := exists_nat_gt (1/η/d)
  have h : 1/η ≤ 1+(m:ℝ)*d := by linarith [(div_lt_iff₀ hd).mp hm]
  obtain ⟨N,_,win⟩ := window_cutoff (m+1) hd he
  refine ⟨H+L+N,?_⟩
  intro n hn F hF
  obtain ⟨large,big⟩ := win n (by omega)
  have b : 1 ≤ η*d^2*n := big.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (Nat.sub_le n (m+1))) (by positivity))
  have af := (fit a ha).trans (by omega : L ≤ n)
  obtain ⟨D,hD⟩ := core_exists af
  obtain ⟨cross,_,anti,eq⟩ := (realized (k := n/2) af).2 D hD
  have lower := antichain_lower hd du he h large b (by omega) approx af hF.2.1
    (eq.ge.trans (hF.2.2 _ cross anti))
  have close : |1/2+2*d-1/2| < δ := by rw [add_sub_cancel_left,abs_of_pos (by positivity)]; exact dδ
  obtain ⟨b,hb,C,hC,err⟩ := stab n (by omega) _ close _ (closure_up F)
    (closure_cross hF.1) (by unfold η at lower; linarith only [lower])
  have le : (9/20:ℝ)^L ≤ (9/20:ℝ)^C.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hC.le.trans (fit b hb))
  exact ⟨b,hb,C,hC,(sub_closure F).trans (containment hr ht (by linarith : 9/20 ≤ 1/2+2*d)
    (by linarith) hC (closure_cross hF.1) (by linarith only [err,le]))⟩

end NearHalf
