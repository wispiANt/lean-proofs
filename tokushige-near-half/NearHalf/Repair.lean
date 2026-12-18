module

public import NearHalf.Deficit

@[expose] public section

/-! The exact uniform repair, with only two helper rows needed. -/
open EF Finset
noncomputable section
namespace NearHalf
variable {n N k a t r m : ℕ} {C U V J X : PointSet n} {F : Family n}
    {e : Fin N ↪ Fin n}

theorem dual_density {G : Family N} {j : ℕ} (h : Uniform j G) (hj : j ≤ N) :
    density (dual G) (N-j) = density G j := by
  have hu : Uniform (N-j) (dual G) := by
    intro X hx
    have eq := h _ (mem_dual.mp hx)
    rw [card_compl,Fintype.card_fin] at eq
    have := card_finset_fin_le X
    omega
  rw [density_uniform hu,density_uniform h,card_dual,Nat.choose_symm hj]

theorem join_small (fr : Frame C e) (hj : J ⊆ C) (hu : U ⊆ C) (hv : V ⊆ C)
    {R S T : PointSet N} (dis : R ∩ S ⊆ Tᶜ) :
    (X ∩ joinTail e J T ∩ joinTail e U R ∩ joinTail e V S) ⊆ X ∩ J ∩ U ∩ V := by
  intro x hx
  simp only [mem_inter,joinTail,mem_union] at hx ⊢
  by_cases h : x ∈ C
  · have out (Y : PointSet N) : x ∉ Y.map e := fun m => mem_compl.mp (frame_out fr Y m) h
    simpa only [out,or_false] using hx
  have j : x ∉ J := fun m => h (hj m)
  have u : x ∉ U := fun m => h (hu m)
  have v : x ∉ V := fun m => h (hv m)
  simp only [j,u,v,false_or] at hx
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hx.1.1.2
  have hy' : y ∈ R ∩ S := mem_inter.mpr ⟨(mem_map' e).mp hx.1.2,(mem_map' e).mp hx.2⟩
  exact (mem_compl.mp (dis hy') hy).elim

theorem overlap_witness (fr : Frame C e) (hf : Uniform k F)
    (hk : C.card ≤ k) (wide : k+C.card ≤ N) (near : 5*k ≤ 3*N)
    (hj : J ⊆ C) (hu : U ⊆ C) (hv : V ⊆ C) {b : ℝ}
    (missU : density (missing e F U k) (k-U.card) ≤ b)
    (missV : density (missing e F V k) (k-V.card) ≤ b)
    (gap : (2*b)^2 < density (fiber e F J) (k-J.card)) :
    ∃ T ∈ fiber e F J, ∃ R ∈ fiber e F U, ∃ S ∈ fiber e F V, R ∩ S ⊆ Tᶜ := by
  let l := 2*k-N
  let A := dual (fiber e F J)
  have uc := card_le_card hu
  have vc := card_le_card hv
  have jc := card_le_card hj
  have h₁ : l ≤ k-U.card := by unfold l; omega
  have h₂ : l ≤ k-V.card := by unfold l; omega
  have h₃ : k-U.card + (k-V.card) ≤ N+l := by unfold l; omega
  have h₄ : 2*l ≤ N-(k-J.card) := by unfold l; omega
  have lower : density (fiber e F J) (k-J.card) ≤ density (shadowAt l A) l ^ 2 := by
    rw [← dual_density (fiber_uniform fr hj hf) (by omega)]
    exact independent_shadow A h₄ (Nat.sub_le _ _)
  by_contra no
  have upper : density (shadowAt l A) l ≤ 2*b := by
    apply le_trans _ (show density (missing e F U k) (k-U.card) +
        density (missing e F V k) (k-V.card) ≤ 2*b by linarith)
    refine overlap_bound A _ _ (by omega) h₁ h₂ h₃ ?_
    intro R S hr hs hit
    obtain ⟨_,Z,hz,sub⟩ := mem_shadow.mp hit
    by_cases r : R ∈ fiber e F U
    · right
      refine mem_sdiff.mpr ⟨mem_level.mpr hs,fun s => ?_⟩
      exact no ⟨Zᶜ,mem_dual.mp hz,R,r,S,s,by simpa using sub⟩
    · exact Or.inl (mem_sdiff.mpr ⟨mem_level.mpr hr,r⟩)
  exact gap.not_ge (lower.trans (pow_le_pow_left₀ (density_nn _ _) upper 2))

/-- Unused helper rows spend their omission budgets on the surviving core.
The last two rows have to kill the common tail as well. -/
theorem layer_spend (fr : Frame C e) (hj : J ⊆ C) (ht : 1 ≤ t)
    (witness : ∀ U V, Allowed C a U → Allowed C a V →
      ∃ T ∈ fiber e F J, ∃ R ∈ fiber e F U, ∃ S ∈ fiber e F V, R ∩ S ⊆ Tᶜ)
    (hm : 2 ≤ m) (h : ∀ T ∈ fiber e F J, Meet t m F (X ∩ joinTail e J T)) :
    t+m*a ≤ (X ∩ J).card := by
  induction m,hm using Nat.le_induction generalizing X with
  | base =>
    rw [show t+2*a = t+a+a by omega]
    apply spend_any (C := C) (by omega)
    intro U u
    apply spend_any (C := C) ht
    intro V v
    obtain ⟨T,ht',R,hr,S,hs,dis⟩ := witness U V u v
    exact (meet_zero (meet_step (meet_step (h T ht') (mem_fiber.mp hr))
      (mem_fiber.mp hs))).trans (card_le_card (join_small fr hj u.1 v.1 dis))
  | succ m hm ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    apply spend_any (C := C) (by omega)
    intro U u
    obtain ⟨_,_,R,hr,_⟩ := witness U U u u
    have h' (T) (hT : T ∈ fiber e F J) : Meet t m F ((X ∩ joinTail e U R) ∩ joinTail e J T) := by
      rw [inter_right_comm]
      exact meet_step (h T hT) (mem_fiber.mp hr)
    apply (ih h').trans
    apply card_le_card
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
    have h₃ := mem_inter.mp h₁
    have out : x ∉ R.map e := fun hx => mem_compl.mp (frame_out fr R hx) (hj h₂)
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨h₃.1,h₂⟩,(mem_union.mp h₃.2).resolve_right out⟩

def tolerance (h : ℕ) : ℝ := 1/(2*8^h)^2

theorem tol_pos (h : ℕ) : 0 < tolerance h := by unfold tolerance; positivity

theorem tol_le {i j : ℕ} (h : i ≤ j) : tolerance j ≤ tolerance i := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) h) (by norm_num)) _

theorem exact_layer (fr : Frame C e) (hn : N = n-C.card)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hc : C.card = t+r*a)
    (hf : Uniform k F) (cross : Intersecting r t F)
    (hk : C.card ≤ k) (wide : k+C.card ≤ N) (near : 5*k ≤ 3*N)
    (left : n+4*C.card ≤ 4*k) (right : 4*k+4*C.card ≤ 3*n)
    (maximal : (layer C a k).card ≤ F.card)
    (small : ∀ J ⊆ C, a < (C \ J).card →
      density (fiber e F J) (k-J.card) < tolerance C.card) :
    F = layer C a k := by
  apply eq_of_subset_of_card_le _ maximal
  by_contra no
  obtain ⟨J,hj,bad,ne,peak⟩ := outside_peak fr hf no
  let b := density (fiber e F J) (k-J.card)
  have pos : 0 < b := by
    unfold b
    rw [density_uniform (fiber_uniform fr hj hf)]
    exact div_pos (by exact_mod_cast card_pos.mpr ne)
      (by exact_mod_cast Nat.choose_pos (show k-J.card ≤ N by omega))
  have gap : (2*(8^C.card*b))^2 < b := by
    have le : b < 1/(2*8^C.card)^2 := small J hj bad
    have h := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp le) pos
    linarith only [h]
  have loss {U} (u : Allowed C a U) := deficit fr hn hf hk (by omega) left right maximal hj peak u
  cases r with
  | zero => omega
  | succ m =>
    have all : Meet t (m+1) F univ := cross
    have meet (T) (hT : T ∈ fiber e F J) := meet_step all (mem_fiber.mp hT)
    have low := layer_spend fr hj ht
      (fun _ _ u v => overlap_witness fr hf hk wide near hj u.1 v.1
        (loss u) (loss v) gap) (by omega : 2 ≤ m) meet
    rw [univ_inter] at low
    have h := card_sdiff_add_card_inter C J
    rw [inter_eq_right.mpr hj] at h
    rw [Nat.succ_mul] at hc
    omega

theorem repair_from_mass (fr : Frame C e) (hn : N = n-C.card)
    (hr : 3 ≤ r) (ht : 1 ≤ t) (hc : C.card = t+r*a)
    (hf : Uniform k F) (cross : Intersecting r t F)
    (hk : C.card ≤ k) (wide : k+C.card ≤ N) (near : 5*k ≤ 3*N)
    (left : n+4*C.card ≤ 4*k) (right : 4*k+4*C.card ≤ 3*n)
    (maximal : (layer C a k).card ≤ F.card)
    {p d : ℝ} (hl : 9/20 ≤ p) (hu : p ≤ 11/20) (hd : 0 < d)
    (gap : k+d*N ≤ N*p) (np : 0 < N)
    (big : 1 ≤ tolerance C.card / 2 * d^2 * N)
    (close : distMass p (closure F) (omissions C a) < (9/20:ℝ)^C.card * (tolerance C.card / 2)) :
    F = layer C a k := by
  refine exact_layer fr hn hr ht hc hf cross hk wide near left right maximal ?_
  intro J hj bad
  have mass := forbidden_mass fr hj bad hl hu (closure F)
  have small := lt_of_mul_lt_mul_left (mass.trans_lt close)
    (show (0:ℝ) ≤ (9/20)^C.card by positivity)
  have sub : fiber e F J ⊆ fiber e (closure F) J :=
    fun _ h => mem_fiber.mpr (sub_closure F (mem_fiber.mp h))
  apply lt_of_le_of_lt (density_sub sub _)
  have le : ((k-J.card : ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
  have h := chain_lower (by linarith : 0 < p) hu hd np big
    (fiber_up e J (closure_up F)) (by omega : k-J.card ≤ N) (by linarith)
  linarith only [small,h]

end NearHalf
