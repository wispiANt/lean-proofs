module
public import LargeN.StrictNear
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace LargeN

theorem strictNear : StrictNear :=
  strict_near (fun _ h0 h1 => partition h0 h1) (fun _ h0 h1 => except h0 h1 (oneVertex h0 h1 cells))
    fun _ h0 h1 => core h0 h1 (defect h0 h1) (raise h0 h1) leave (completion theoremT)

/-- On every exceptional set we can leave at most its size plus an absolute constant. -/
lemma linear_leave : ∃ C : ℕ, ∀ (V : Type) (adj : V → V → Prop) (E : Finset V),
    IsTour adj → Unc adj E (#E + C) := by
  obtain ⟨N, h⟩ := main_of_far_near far nearCyclic
  refine ⟨(N+3)^2, fun V adj E ht => ?_⟩
  by_cases hn : N + 3 ≤ #E
  · obtain ⟨P,hp,hq⟩ := h V adj E ht (by omega)
    have := (L0_bounds (n := #E) (by omega)).2
    exact ⟨P,hp,by omega⟩
  have hle := (Nat.choose_le_pow (#E) 2).trans (Nat.pow_le_pow_left (show #E ≤ N+3 by omega) 2)
  exact ⟨∅,⟨by simp,by simp⟩,by omega⟩

theorem outside_strict : ∃ n₀ : ℕ, ∀ (V : Type) (adj : V → V → Prop) (S : Finset V),
    IsTour adj → n₀ ≤ #S → ¬ CyclicOn adj S →
    ∃ P, IsPack adj S P ∧ yus #S < #P := by
  obtain ⟨C,hC⟩ := linear_leave
  obtain ⟨δ,hδ,n₁,h₁⟩ := strictNear (1/8) (by norm_num) (by norm_num)
  obtain ⟨n₂,h₂⟩ := far δ (1/8) hδ (by norm_num)
  refine ⟨n₁+n₂+4*C+16,fun V adj S ht hn hnot => ?_⟩
  have hl := (L0_bounds (n := #S) (by omega)).1
  have hh : 4*(C : ℝ)+16 ≤ #S := by exact_mod_cast (show 4*C+16 ≤ #S by omega)
  have enough : ∀ m, Unc adj S m →
      (m + 3 + 3 * yus #S ≤ (#S).choose 2 ∨ (m : ℝ) ≤ 3/4 * #S + C) →
      ∃ P, IsPack adj S P ∧ yus #S < #P := by
    rintro m ⟨P,hp,h⟩ (b|b)
    · exact ⟨P,hp,by omega⟩
    have b' : (m : ℝ) + 4 ≤ #S := by linarith
    have : m+4 ≤ #S := by exact_mod_cast b'
    exact ⟨P,hp,by omega⟩
  by_cases hd : DistLT adj S (δ * (#S : ℝ)^2)
  · obtain ⟨E,_,he,h⟩ := h₁ V adj S ht (by omega) hd hnot
    obtain ⟨m,hm,g⟩ := h _ (hC V adj E ht)
    apply enough m hm
    exact g.imp_right fun b => by push_cast at b; linarith
  obtain ⟨m,hm,g⟩ := h₂ V adj S ht (by omega) hd
  exact enough m hm (.inr (by linarith [Nat.cast_nonneg (α := ℝ) C, Nat.cast_nonneg (α := ℝ) (#S)]))

/-- Count ordered internal pairs. Rounding down after division by two absorbs the unit slack. -/
lemma internal_count {n : ℕ} (c : Fin n → Fin 3) (hb : Balanced univ c) :
    (#{p ∈ (univ : Finset (Fin n)).offDiag | c p.1 = c p.2} : ℤ) ≤
      2 * ⌈(n : ℝ) * (n - 3) / 6⌉ + 1 := by
  let s (i : Fin 3) := #{v | c v = i}
  have hi : #{p ∈ (univ : Finset (Fin n)).offDiag | c p.1 = c p.2} =
      ∑ i : Fin 3, #(({v | c v = i} : Finset (Fin n)).offDiag) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => c p.1) (t := univ) (by simp)]
    refine sum_congr rfl fun i _ => ?_
    congr 1; ext ⟨x,y⟩
    simp only [mem_filter,mem_offDiag,mem_univ,true_and]
    constructor
    · rintro ⟨⟨ne,e⟩,rfl⟩; exact ⟨rfl,e.symm,ne⟩
    · rintro ⟨e,f,ne⟩; exact ⟨⟨ne,e.trans f.symm⟩,e⟩
  have off : ∀ B : Finset (Fin n), (#B.offDiag : ℤ) = #B * (#B - 1) := fun B => by
    rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  have close (i j : Fin 3) : ((s i : ℤ) - s j)^2 ≤ 1 := by
    have a : s i ≤ s j + 1 := hb i j
    have b : s j ≤ s i + 1 := hb j i
    have e : (s i : ℤ) - s j = 0 ∨ (s i : ℤ) - s j = 1 ∨ (s i : ℤ) - s j = -1 := by omega
    rcases e with e|e|e <;> rw [e] <;> norm_num
  have sum : (n : ℤ) = s 0 + s 1 + s 2 := by
    have h := near_sum univ c
    rw [card_univ,Fintype.card_fin] at h
    exact_mod_cast h.symm
  have ceil : (n : ℤ) * (n-3) ≤ 6 * ⌈(n : ℝ)*(n-3)/6⌉ := by
    have h := Int.le_ceil ((n : ℝ)*(n-3)/6)
    have g : (n : ℝ)*(n-3) ≤ 6 * (⌈(n : ℝ)*(n-3)/6⌉ : ℝ) := by linarith
    exact_mod_cast g
  rw [hi,Fin.sum_univ_three]
  push_cast [off]
  change (s 0 : ℤ)*(s 0-1) + s 1*(s 1-1) + s 2*(s 2-1) ≤ _
  have bound : 3 * ((s 0 : ℤ)*(s 0-1) + s 1*(s 1-1) + s 2*(s 2-1)) ≤
      (n : ℤ)*(n-3)+3 := by
    rw [sum]
    nlinarith [close 0 1, close 1 2, close 0 2]
  omega

lemma has_internal {n : ℕ} {a : Fin n → Fin n → Prop} (ht : IsTournament a)
    (c : Fin n → Fin 3) (hc : ∀ u v, c v = c u + 1 → a u v) {T : Finset (Fin n)}
    (hT : ∃ x y z, a x y ∧ a y z ∧ a x z ∧ T = {x,y,z}) : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ c x = c y := by
  obtain ⟨x,y,z,e,f,g,rfl⟩ := hT
  have h : IsTour a := ht
  by_cases i : c x = c y
  · exact ⟨x,by simp,y,by simp,h.ne e,i⟩
  by_cases j : c y = c z
  · exact ⟨y,by simp,z,by simp,h.ne f,j⟩
  have step (u v : Fin n) (r : a u v) (ne : c u ≠ c v) : c v = c u + 1 := by
    have no : c u ≠ c v + 1 := fun q => h.asymm r (hc _ _ q)
    exact (by decide : ∀ b d : Fin 3, b ≠ d → b ≠ d+1 → d = b+1) _ _ ne no
  have back : c x = c z + 1 := by
    rw [step y z f j, step x y e i]
    generalize c x = b
    revert b; decide
  exact (h.asymm g (hc z x back)).elim

/-- The upper bound works with arbitrary arcs within the three classes. -/
theorem blowup_bound {n : ℕ} (a : Fin n → Fin n → Prop) (ht : IsTournament a)
    (hb : IsBalancedCyclicBlowup a) (P) (hp : IsPacking a P) :
    (#P : ℤ) ≤ ⌈(n : ℝ)*(n-3)/6⌉ := by
  obtain ⟨c,bal,hc⟩ := hb
  let I (T : Finset (Fin n)) := {p ∈ T.offDiag | c p.1 = c p.2}
  have lower : 2 * #P ≤ #(P.biUnion I) := by
    rw [card_biUnion]
    · rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro T hT
      obtain ⟨x,hx,y,hy,ne,e⟩ := has_internal ht c hc (T := T) (hp.1 T hT)
      apply Nat.succ_le_of_lt
      apply one_lt_card.2
      exact ⟨(x,y),mem_filter.2 ⟨mem_offDiag.2 ⟨hx,hy,ne⟩,e⟩,
        (y,x),mem_filter.2 ⟨mem_offDiag.2 ⟨hy,hx,ne.symm⟩,e.symm⟩,fun q => ne (congrArg Prod.fst q)⟩
    intro T hT U hU ne
    refine disjoint_left.2 ?_
    rintro ⟨x,y⟩ hi hj
    obtain ⟨x1,y1,nxy⟩ := mem_offDiag.1 (mem_filter.1 hi).1
    obtain ⟨x2,y2,_⟩ := mem_offDiag.1 (mem_filter.1 hj).1
    exact (not_le.2 (one_lt_card.2 ⟨x,mem_inter.2 ⟨x1,x2⟩,y,mem_inter.2 ⟨y1,y2⟩,nxy⟩))
      (hp.2 T hT U hU ne)
  have sub : P.biUnion I ⊆ I univ := by
    intro p h
    obtain ⟨T,_,hp'⟩ := mem_biUnion.1 h
    obtain ⟨hd,e⟩ := mem_filter.1 hp'
    exact mem_filter.2 ⟨mem_offDiag.2 ⟨mem_univ _,mem_univ _,(mem_offDiag.1 hd).2.2⟩,e⟩
  have hle := lower.trans (card_le_card sub)
  have hu : (#(I univ) : ℤ) ≤ 2 * ⌈(n : ℝ)*(n-3)/6⌉ + 1 := internal_count c bal
  omega

theorem yuster_equality : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ adj : Fin n → Fin n → Prop, IsTournament adj →
      ((∀ P, IsPacking adj P → (#P : ℤ) ≤ ⌈(n : ℝ) * (n - 3) / 6⌉) ↔
       IsBalancedCyclicBlowup adj) := by
  obtain ⟨N,h⟩ := outside_strict
  refine ⟨N+3, fun n hn a ht => ⟨?_,blowup_bound a ht⟩⟩
  intro upper
  by_contra hnot
  have nc : ¬ CyclicOn a univ := by
    rintro ⟨c,b,w⟩
    exact hnot ⟨c,b,fun u v => w u (mem_univ _) v (mem_univ _)⟩
  obtain ⟨P,hp,hgt⟩ := h _ a univ ht (by simp; omega) nc
  rw [card_univ,Fintype.card_fin] at hgt
  have u := upper P ⟨fun T hT => by
    obtain ⟨x,y,z,e,f,g,r⟩ := (hp.1 T hT).2
    exact ⟨x,y,z,e,f,g,by rw [r]; ext; simp⟩,fun T hT U hU ne => by
      refine le_trans (card_le_card ?_) (hp.2 T hT U hU ne)
      intro v hv; simpa using hv⟩
  have hl : ⌈(n : ℝ)*(n-3)/6⌉ ≤ (yus n : ℤ) := by
    rw [Int.ceil_le,div_le_iff₀ (by norm_num)]
    have e : n * (n - 3) ≤ 6 * yus n := by unfold yus; omega
    have g : (n : ℝ) * ((n - 3 : ℕ) : ℝ) ≤ 6 * yus n := by exact_mod_cast e
    rw [Nat.cast_sub (by omega : 3 ≤ n)] at g
    push_cast at g ⊢; linarith
  omega

end LargeN
