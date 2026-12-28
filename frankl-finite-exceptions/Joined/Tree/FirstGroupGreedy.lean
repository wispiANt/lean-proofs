module

public import Joined.Tree.ClippedNesting
public import Joined.Tree.CompletedMerge
public import Joined.Tree.GreedyOrders
public import Joined.Tree.GroupSizes
public import Joined.Tree.TreeOrderRoom

@[expose] public section

open Finset Window

namespace WindowTree

/-- Greedy reads below the first completed group always certify the
joined clipped partition, including artificial bottom rows. -/
theorem clipped_greedy_partition {m N n r a b K g L M : ℕ} {D : Family n}
    (hD : Shifted D) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hLM : L ≤ M) (hrows : 5*(a+b) ≤ 3*r) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (cap₁ cap₂ : ℤ) (hcap₁ : -(a : ℤ)*M ≤ cap₁) (hcap₂ : -(b : ℤ)*M ≤ cap₂) :
    let lo₁ := -(a : ℤ)*M
    let hi₁ := (a : ℤ)*L
    let lo₂ := -(b : ℤ)*M
    let hi₂ := (b : ℤ)*L
    let test₁ := clippedPartition D (univ.map σ) a (K+g) (K-M) (K+L)
    let test₂ := clippedPartition D (univ.map σ) b (K+g) (K-M) (K+L)
    let c := greedyRankCutoffs σ τ (a*K) (a*g) (b*K) (b*g)
      lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ test₁ test₂
    c.1+c.2 ∈ Icc (-((a+b : ℕ) : ℤ)*M) (((a+b : ℕ) : ℤ)*L) ∧
      clippedPartition D (univ.map σ) (a+b) (K+g) (K-M) (K+L)
        (chainPool σ τ ((a+b)*K) ((a+b)*g) (c.1+c.2)) := by
  intro lo₁ hi₁ lo₂ hi₂ test₁ test₂ c
  have hh₁ : lo₁ ≤ hi₁ := le_trans
    (show lo₁ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
    (show 0 ≤ hi₁ from mul_nonneg (by positivity) (by positivity))
  have hh₂ : lo₂ ≤ hi₂ := le_trans
    (show lo₂ ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity))
    (show 0 ≤ hi₂ from mul_nonneg (by positivity) (by positivity))
  have hroom := greedy_room_of_group_size r a b K g L M m N hrows hLM hMK hMg hI hO
  have hM : M ≤ K := by omega
  have hsz₁ (z : ℤ) (hz : z ∈ Icc lo₁ hi₁) :
      0 ≤ ((a*K : ℕ) : ℤ)+z ∧ ((a*K : ℕ) : ℤ)+z ≤ m ∧
        0 ≤ ((a*g : ℕ) : ℤ)-z ∧ ((a*g : ℕ) : ℤ)-z ≤ N := by
    obtain ⟨hzi,hzo,hwi,hwo,hi,ho⟩ := hroom z hi₂ hz (mem_Icc.mpr ⟨hh₂,le_rfl⟩)
    have hzI := Int.toNat_of_nonneg hzi
    have hzO := Int.toNat_of_nonneg hzo
    exact ⟨hzi,by omega,hzo,by omega⟩
  have hn₁ : ∀ z t, lo₁ < z → z ≤ t → t ≤ hi₁ →
      test₁ (chainPool σ τ (a*K) (a*g) t) → test₁ (chainPool σ τ (a*K) (a*g) z) := by
    intro z t hz hzt hth hp
    simp only [← chainBlock_zero σ τ] at hp ⊢
    exact clipped_chainBlock_nesting σ τ hd hsep hD hM 0 0
      (by simpa only [Nat.cast_zero,zero_add] using hsz₁) z t hz.le hzt hth hp
  obtain ⟨hz,hpre⟩ := capped_chain_success lo₁ hi₁ cap₁ hh₁ hcap₁
    (fun t => test₁ (chainPool σ τ (a*K) (a*g) t)) hn₁
  change c.1 ∈ Icc lo₁ hi₁ at hz
  change c.1 = lo₁ ∨ test₁ (chainPool σ τ (a*K) (a*g) c.1) at hpre
  let s := (((a*K : ℕ) : ℤ)+c.1).toNat
  let u := (((a*g : ℕ) : ℤ)-c.1).toNat
  have hn₂ := clipped_chainBlock_nesting (b := b) (K := K) (g := g) (L := L)
    σ τ hd hsep hD hM s u (fun w hw => by
      obtain ⟨_,_,hwi,hwo,hi,ho⟩ := hroom c.1 w hz hw
      exact ⟨hwi,hi,hwo,ho⟩)
  obtain ⟨hw,hpost⟩ := capped_chain_success lo₂ hi₂ cap₂ hh₂ hcap₂
    (fun t => test₂ (chainBlock σ τ s u (b*K) (b*g) t))
    (fun j k hj hjk hk => hn₂ j k hj.le hjk hk)
  change c.2 ∈ Icc lo₂ hi₂ at hw
  change c.2 = lo₂ ∨ test₂ (chainBlock σ τ s u (b*K) (b*g) c.2) at hpost
  have bot_cast (ρ : ℕ) :
      ((ρ*(K-M) : ℕ) : ℤ) = ((ρ*K : ℕ) : ℤ) - (ρ : ℤ)*M := by
    push_cast [Int.ofNat_sub hM]
    ring
  have bot_cast_out (ρ : ℕ) :
      ((ρ*(g+M) : ℕ) : ℤ) = ((ρ*g : ℕ) : ℤ) + (ρ : ℤ)*M := by
    push_cast
    ring
  have hpass₁ : test₁ (chainPool σ τ (a*K) (a*g) c.1) := by
    rcases hpre with he | hpass
    · rw [he,← chainBlock_zero σ τ]
      have hb := hsz₁ lo₁ (mem_Icc.mpr ⟨le_rfl,hh₁⟩)
      have hi := hb.2.1
      have ho := hb.2.2.2
      exact clipped_chainBlock_bottom (b := a) D σ τ hd hM 0 0
        (by rw [← Int.ofNat_le, Nat.cast_add,bot_cast, Nat.cast_zero, zero_add]; dsimp [lo₁] at hi; push_cast; linarith only [hi])
        (by rw [← Int.ofNat_le, Nat.cast_add,bot_cast_out, Nat.cast_zero, zero_add];
            dsimp [lo₁] at ho; push_cast; linarith only [ho])
    · exact hpass
  have hpass₂ : test₂ (chainBlock σ τ s u (b*K) (b*g) c.2) := by
    rcases hpost with he | hpass
    · rw [he]
      obtain ⟨_,_,_,_,hi,ho⟩ := hroom c.1 lo₂ hz (mem_Icc.mpr ⟨le_rfl,hh₂⟩)
      change (s : ℤ)+((b*K : ℕ) : ℤ)+lo₂ ≤ m at hi
      change (u : ℤ)+((b*g : ℕ) : ℤ)-lo₂ ≤ N at ho
      exact clipped_chainBlock_bottom (b := b) D σ τ hd hM s u
        (by rw [← Int.ofNat_le, Nat.cast_add,bot_cast]; simp only [lo₂] at hi; linarith only [hi])
        (by rw [← Int.ofNat_le, Nat.cast_add,bot_cast_out]; simp only [lo₂] at ho; linarith only [ho])
    · exact hpass
  obtain ⟨hzi,hzo,hwi,hwo,_,_⟩ := hroom c.1 c.2 hz hw
  obtain ⟨hdis,hjoin⟩ := chainBlock_join σ τ hd (a*K) (a*g) (b*K) (b*g) c.1 c.2
    hzi hzo hwi hwo
  constructor
  · have h1 := mem_Icc.mp hz
    have h2 := mem_Icc.mp hw
    apply mem_Icc.mpr
    dsimp [lo₁,lo₂,hi₁,hi₂] at h1 h2
    push_cast
    exact ⟨by linarith only [h1.1,h2.1],by linarith only [h1.2,h2.2]⟩
  · rw [Nat.add_mul,Nat.add_mul,← hjoin]
    exact clippedPartition_merge hdis hpass₁ hpass₂


/-- At the first completed group, the clipped child law either
certifies a completed parent or incurs precisely the bad-pool repair. -/
theorem first_completed_greedy_partition {m N n r a b K g L M J q : ℕ} {D : Family n}
    (hD : Shifted D) (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (hsep : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y)
    (hab : 0 < a+b) (hLM : L ≤ M) (hrows : 5*(a+b) ≤ 3*r) (hMK : 8*M ≤ K) (hMg : 8*M ≤ g)
    (hclip : (2*((a+b : ℕ) : ℤ)-1)*L ≤ M) (hI : r*K ≤ m) (hO : 4*(r*g) ≤ 5*N)
    (cap₁ cap₂ : ℤ) (hcap₁ : -(a : ℤ)*M ≤ cap₁) (hcap₂ : -(b : ℤ)*M ≤ cap₂) :
    let lo₁ := -(a : ℤ)*M
    let hi₁ := (a : ℤ)*L
    let lo₂ := -(b : ℤ)*M
    let hi₂ := (b : ℤ)*L
    let test₁ := clippedPartition D (univ.map σ) a (K+g) (K-M) (K+L)
    let test₂ := clippedPartition D (univ.map σ) b (K+g) (K-M) (K+L)
    let c := greedyRankCutoffs σ τ (a*K) (a*g) (b*K) (b*g)
      lo₁ hi₁ cap₁ lo₂ hi₂ cap₂ test₁ test₂
    c.1+c.2 ∈ Icc (-((a+b : ℕ) : ℤ)*M) (((a+b : ℕ) : ℤ)*L) ∧
      (upperRankRepair D (univ.map σ) (a+b) (K+g) (K+L) (J*(a+b)/q)
        (chainPool σ τ ((a+b)*K) ((a+b)*g) (c.1+c.2)) ∨
          c.1+c.2 ≤ -((a+b : ℕ) : ℤ)*L) := by
  intro lo₁ hi₁ lo₂ hi₂ test₁ test₂ c
  obtain ⟨hc,hpass⟩ := clipped_greedy_partition (L := L) hD σ τ hd hsep
    hLM hrows hMK hMg hI hO cap₁ cap₂ hcap₁ hcap₂
  refine ⟨hc,?_⟩
  rcases clippedPartition_completed_or_low (budget := J*(a+b)/q) hpass with h | h
  · exact Or.inl h
  · right
    let z := c.1+c.2
    have hM : M ≤ K := by omega
    have hpos : 0 < a+b := hab
    have hbc : (0 : ℤ) ≤ ((a+b : ℕ) : ℤ) := by positivity
    have hK : (0 : ℤ) ≤ K := by positivity
    have hM' : (L : ℤ) ≤ M := by exact_mod_cast hLM
    have hK' : (8 : ℤ)*M ≤ K := by exact_mod_cast hMK
    have hrows' : 5*((a+b : ℕ) : ℤ) ≤ 3*r := by exact_mod_cast hrows
    have hI' : (r : ℤ)*K ≤ m := by exact_mod_cast hI
    have hbounds := mem_Icc.mp hc
    have hz0 : 0 ≤ (((a+b)*K : ℕ) : ℤ)+z := by
      dsimp [z]
      push_cast at hbounds ⊢
      nlinarith only [hbounds.1,mul_le_mul_of_nonneg_left (show (M : ℤ) ≤ K by omega)
        (show (0 : ℤ) ≤ (a : ℤ)+b by positivity)]
    have hz1 : (((a+b)*K : ℕ) : ℤ)+z ≤ m := by
      dsimp [z]
      push_cast at hbounds hrows' ⊢
      nlinarith only [hbounds.2,hI',mul_le_mul_of_nonneg_left hM'
        (show (0 : ℤ) ≤ (a : ℤ)+b by positivity),mul_le_mul_of_nonneg_left hK'
        (show (0 : ℤ) ≤ (a : ℤ)+b by positivity),mul_le_mul_of_nonneg_right hrows' hK,
        mul_nonneg (show (0 : ℤ) ≤ r by positivity) hK]
    have hcard := chainBlock_inside_card (K := (a+b)*K) (g := (a+b)*g) σ τ hd 0 0 z (by omega)
    rw [chainBlock_zero] at hcard
    change ((chainPool σ τ ((a+b)*K) ((a+b)*g) z) ∩ univ.map σ).card ≤
      K-M+(a+b-1)*(K+L) at h
    rw [hcard] at h
    have hz' : ((((a+b)*K : ℕ) : ℤ)+z).toNat ≤ K-M+(a+b-1)*(K+L) := h
    apply Int.ofNat_le.mpr at hz'
    rw [Int.toNat_of_nonneg hz0] at hz'
    have hAB : 1 ≤ a+b := hpos
    push_cast [Int.ofNat_sub hM,Int.ofNat_sub hAB] at hz' hclip ⊢
    dsimp [z] at hz'
    nlinarith only [hz',hclip]

end WindowTree
