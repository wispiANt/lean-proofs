module

public import Dow.Trim

@[expose] public section
attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

open Finset
namespace Dow.Trim

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {s : ℕ}

lemma subarc (x t : ZMod p) {a b l : ℕ} (h : a+b ≤ l) :
    arc (x+a • t) t b ⊆ arc x t l := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hw
  exact mem_arc.mpr ⟨a+i,by omega,by rw [nsmul_eq_mul,Nat.cast_add]; ring⟩

lemma pieces (x : ZMod p) (ht : t ≠ 0) {a b : ℕ} (h : a+b ≤ p) :
    Disjoint (arc x t a) (arc (x+a • t) t b) := by
  apply disjoint_left.mpr
  intro w hw hw'
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hw'
  rw [mem_arc_iff_val ht (by omega : a ≤ p), nsmul_eq_mul, add_assoc,add_sub_cancel_left,
    ← add_mul, ← Nat.cast_add, mul_div_cancel_right₀ _ ht,
    ZMod.val_natCast_of_lt (by omega : a+i < p)] at hw
  omega

lemma strip (H : Finset (ZMod p)) (ht : t ≠ 0) (x : ZMod p) (n : ℕ) {δ : ℕ}
    (hp : n*s ≤ p) (h : #(H ∩ arc x t (n*s)) < n*(δ+1)) :
    ∃ i : ℕ, i+s ≤ n*s ∧ #(H ∩ arc (x+i • t) t s) ≤ δ := by
  induction n generalizing x with
  | zero => simp at h
  | succ n ih =>
    rw [Nat.succ_mul] at hp h ⊢
    rw [Nat.succ_mul] at h
    by_cases he : #(H ∩ arc x t s) ≤ δ
    · exact ⟨0,by omega,by simpa⟩
    have hd := pieces x ht (show s+n*s ≤ p by omega)
    have he' : (H ∩ arc x t s) ∪ (H ∩ arc (x+s • t) t (n*s)) ⊆ H ∩ arc x t (n*s+s) := by
      apply union_subset
      · apply inter_subset_inter_left
        simpa using subarc x t (a := 0) (b := s) (l := n*s+s) (by omega)
      · exact inter_subset_inter_left (subarc _ _ (by omega))
    have hh := card_le_card he'
    rw [card_union_of_disjoint (hd.mono inter_subset_right inter_subset_right)] at hh
    obtain ⟨i,hi,hc⟩ := ih (x+s • t) (by omega) (by omega)
    exact ⟨s+i,by omega, by rw [add_smul,← add_assoc]; exact hc⟩

lemma choose_run (H : Finset (ZMod p)) (ht : t ≠ 0) (x : ZMod p) {l δ : ℕ}
    (hs : 0 < s) (hl : 2000000*s ≤ l) (hp : l ≤ p)
    (he : #(H ∩ arc x t l) < 1000000*(δ+1)) :
    ∃ y : ZMod p, ∃ m : ℕ, l ≤ m+2000000*s ∧ s ≤ m ∧ m ≤ l ∧
      arc y t m ⊆ arc x t l ∧ #(H ∩ arc y t s) ≤ δ ∧
      #(H ∩ arc (y+(m-s) • t) t s) ≤ δ := by
  have h (i : ℕ) (hi : i+1000000*s ≤ l) :=
    strip H ht (x+i • t) 1000000 (s := s) (by omega)
      ((card_le_card (inter_subset_inter_left (subarc x t hi))).trans_lt he)
  obtain ⟨i,hi,h1⟩ := h 0 (by omega)
  obtain ⟨j,hj,h2⟩ := h (l-1000000*s) (by omega)
  let m := l-1000000*s+j+s-i
  refine ⟨x+i • t,m,by unfold m; omega,by unfold m; omega,by unfold m; omega,
    subarc x t (by unfold m; omega),by simpa using h1,?_⟩
  rw [add_assoc,← add_smul,show i+(m-s) = l-1000000*s+j by unfold m; omega,
    add_smul,← add_assoc]
  exact h2

lemma impossible (H : Finset (ZMod p)) (ht : t ≠ 0) (hs : 0 < s)
    {U : Finset ℕ} (hu : U ⊆ range (s+1)) (hs' : s ∈ U)
    (hb : ∀ i ∈ U, loss H (i • t) + 2 ≤ #U)
    (k : ℕ) {x y : ZMod p} {l m e : ℕ}
    (hl : (k+1)*(2000000*s) ≤ l) (hm : (k+1)*(2000000*s) ≤ m)
    (hlp : l ≤ p) (hmp : m ≤ p)
    (hd : Disjoint (arc x t l) (arc y t m))
    (h1 : #(H ∩ arc x t l) ≤ e) (h2 : #(Hᶜ ∩ arc y t m) ≤ e)
    (he : e ≤ 4000*s) (hk : e < 2^k) : False := by
  induction k generalizing x y l m e
  all_goals
    rw [Nat.succ_mul] at hl hm
    let δ := e / 1000000
    obtain ⟨x',l',hl',hl1,hl2,hx,hx1,hx2⟩ :=
      choose_run H ht x (δ := δ) hs (by omega) hlp (by unfold δ; omega)
    obtain ⟨y',m',hm',hm1,hm2,hy,hy1,hy2⟩ :=
      choose_run Hᶜ ht y (δ := δ) hs (by omega) hmp (by unfold δ; omega)
    have hsub {a : ZMod p} {b : ℕ} (h : s ≤ b) : arc a t s ⊆ arc a t b := by
      simpa using subarc a t (a := 0) (b := s) (l := b) (by omega)
    have hδ : 20*δ ≤ s := by unfold δ; omega
    obtain ⟨hp,ha⟩ := local_bound H ht x' y' hl1 (by omega) hδ hx1 hx2 hy1
      (hd.symm.mono ((hsub hm1).trans hy) hx) hu hs' hb
    have hp' : 0 < e := by unfold δ at hp; omega
    try rw [pow_zero] at hk; omega
  rename_i k ih
  have hb' : ∀ i ∈ U, loss Hᶜ (i • t) + 2 ≤ #U := by simpa only [loss_compl] using hb
  obtain ⟨_,hc⟩ := local_bound Hᶜ ht y' x' hm1 (by omega) hδ hy1 hy2
    (by simpa only [compl_compl] using hx1) (hd.mono ((hsub hl1).trans hx) hy) hu hs' hb'
  rw [pow_succ] at hk
  exact ih (by omega) (by omega) (by omega) (by omega) (hd.mono hx hy) ha hc
    (by unfold δ; omega) (by unfold δ; omega)

end Dow.Trim
