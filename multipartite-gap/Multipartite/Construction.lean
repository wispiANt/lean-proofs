module
public import Multipartite.OuterDirections
public import Multipartite.InnerRepair
@[expose] public section
namespace Gap.Construction
open Finset Real Law Inner
open scoped Classical
noncomputable section
variable {X B O D I : Type} [Fintype B]

def Light (b : X → B) (S : Finset X) (t a : ℕ) :=
  (univ.filter fun i => t < (S.filter fun x => b x = i).card).card ≤ a

theorem light_of_load (b : X → B) (S : Finset X) {t a : ℕ}
    (h : ((univ.filter fun i => (t : ℝ) < load S {i} b).card : ℝ) ≤ a) :
    Light b S t a := by
  have he : (univ.filter fun i => (t : ℝ) < load S {i} b) =
      univ.filter fun i => t < (S.filter fun x => b x = i).card := by
    ext i
    simp [load]
  rw [he] at h
  exact Nat.cast_le.mp h

omit [Fintype B] in
theorem spread_of_load (b : X → B) (W M : Finset X) (H : Finset B)
    (h : load W H b < ((W \ M).card : ℝ)) :
    (trim b W H \ M).Nonempty := by
  by_contra hn
  have hs : W \ M ⊆ W.filter fun x => b x ∈ H := by
    intro x hx
    obtain ⟨hw,hm⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨hw,?_⟩
    exact by_contra fun he => hn ⟨x,mem_sdiff.mpr ⟨mem_trim.mpr ⟨hw,he⟩,hm⟩⟩
  exact h.not_ge (Nat.cast_le.mpr (card_le_card hs))

omit [Fintype B] in
theorem meet_of_load (b : X → B) (W Y M : Finset X) (H J : Finset B)
    {c : ℕ} (sub : M ⊆ W ∩ Y)
    (h : load M (H ∪ J) b < (M.card : ℝ) - c) :
    c ≤ (trim b W H ∩ trim b Y J).card := by
  have hs : M ⊆ (M.filter fun x => b x ∈ H ∪ J) ∪ (trim b W H ∩ trim b Y J) := by
    intro x hx
    obtain ⟨hw,hy⟩ := mem_inter.mp (sub hx)
    by_cases he : b x ∈ H ∪ J
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,he⟩)
    exact mem_union_right _ (mem_inter.mpr ⟨mem_trim.mpr ⟨hw,fun h' => he (mem_union_left _ h')⟩,
      mem_trim.mpr ⟨hy,fun h' => he (mem_union_right _ h')⟩⟩)
  have hu := (card_le_card hs).trans (card_union_le _ _)
  have hv : (M.filter fun x => b x ∈ H ∪ J).card + c < M.card := by
    unfold load at h
    exact_mod_cast (lt_sub_iff_add_lt.mp h)
  omega

def Mix (W : O → Finset X) (Y : D → Finset X) : O ⊕ D → Finset X :=
  Sum.elim W Y

abbrev Checks (O D : Type) := O ⊕ (O × (O ⊕ D))

variable [Fintype X] [Fintype O] [Fintype D] [Nonempty B]

theorem packing (W : O → Finset X) (Y : D → Finset X) (p : O → I)
    {m a t c s : ℕ} {u v w r : ℝ}
    (size : ∀ i, (Mix W Y i).card = m)
    (pair : ∀ o i, (Sum.elim (fun j => p o ≠ p j) (fun _ => True) i) →
      s ≤ (W o ∩ Mix W Y i).card)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (mean : (m : ℝ) / Fintype.card B ≤ (1-u)*t)
    (lossW : (m : ℝ) * (4*a / (Fintype.card B : ℝ)) * (exp v-1) - v*w ≤ -r)
    (lossM : (s : ℝ) * (4*a / (Fintype.card B : ℝ)) * (exp v-1) - v*(s-(c : ℝ)) ≤ -r)
    (budget : (Fintype.card (O ⊕ D) : ℝ) *
        ((2:ℝ)^Fintype.card B * exp (-(u^2*((t:ℝ)*a))/2)) +
      (Fintype.card (Checks O D) : ℝ) * ((2:ℝ)^Fintype.card B * exp (-r)) < 1) :
    ∃ b : X → B, (∀ o, Light b (W o) t a) ∧ (∀ y, Light b (Y y) t a) ∧
      (∀ o M, w < ((W o \ M).card : ℝ) → ∀ H : Finset B, H.card ≤ 2*a →
        (trim b (W o) H \ M).Nonempty) ∧
      (∀ y, ∀ H : Finset B, H.card ≤ 2*a → ∀ o, ∀ J : Finset B, J.card ≤ 2*a →
        c ≤ (trim b (W o) J ∩ trim b (Y y) H).card) ∧
      (∀ o j, p o ≠ p j → ∀ H J : Finset B, H.card ≤ 2*a → J.card ≤ 2*a →
        c ≤ (trim b (W o) H ∩ trim b (W j) J).card) := by
  let Z (q : O × (O ⊕ D)) := W q.1 ∩ Mix W Y q.2
  choose K hK hc using fun q => exists_subset_card_eq (min_le_right s (Z q).card)
  let R : Checks O D → Finset X := Sum.elim W K
  let z : Checks O D → ℝ := Sum.elim (fun _ => w) (fun _ => s-(c:ℝ))
  have hl (j : Checks O D) : (R j).card * (4*(a:ℝ) / Fintype.card B) *
      (exp v - 1) - v*z j ≤ -r := by
    cases j with
    | inl o =>
      rw [show (R (.inl o)).card = m from size (.inl o)]
      exact lossW
    | inr q =>
      have he : ((K q).card : ℝ) ≤ s := Nat.cast_le.mpr ((hc q).trans_le (min_le_left _ _))
      exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he (by positivity))
        (sub_nonneg.mpr (one_le_exp hv))) le_rfl) lossM
  obtain ⟨b,hb,hd⟩ := buckets (B := B) (Mix W Y) R z a t (by positivity)
    u hu hu' (by intro i; rw [size]; exact mean) (fun _ => v) (fun _ => hv) r hl budget
  have hp (o : O) (i : O ⊕ D) (hi : Sum.elim (fun j => p o ≠ p j) (fun _ => True) i)
      (H J : Finset B) (hH : H.card ≤ 2*a) (hJ : J.card ≤ 2*a) :
      c ≤ (trim b (W o) H ∩ trim b (Mix W Y i) J).card := by
    have hsize : (K (o,i)).card = s := (hc _).trans (min_eq_left (pair o i hi))
    refine meet_of_load b _ _ _ _ _ (hK (o,i)) ?_
    rw [hsize]
    apply hd (.inr (o,i))
    have := card_union_le H J
    exact_mod_cast (show (H ∪ J).card ≤ 4*a by omega)
  refine ⟨b,fun o => light_of_load _ _ (hb (.inl o)),fun y => light_of_load _ _ (hb (.inr y)),
    ?_,fun y H hH o J hJ => hp o (.inr y) trivial J H hJ hH,
    fun o j h => hp o (.inl j) h⟩
  intro o M hm H hH
  refine spread_of_load b _ _ _ ((hd (.inl o) H ?_).trans hm)
  exact_mod_cast (show H.card ≤ 4*a by omega)


open Outer
variable {P F : Type} [Fintype P] [Fintype F] [Field F] [Fintype I]

/-- Rounding is needed only for the sets of the prescribed sizes,
after placing the bound on the number of overloaded buckets. -/
def Rounding (X B O D : Type) [Fintype X] [Fintype B]
    (M a T n t L g : ℕ) :=
  ∀ (W : O → Finset X) (Y : D → Finset X) (b : X → B),
    (∀ i, (Mix W Y i).card = M) → (∀ o, Light b (W o) t a) →
    (∀ y, Light b (Y y) t a) → Rounded W Y b T n t L (2*a) g

theorem construct {m N L T k r n t a c s g : ℕ} [Fact T.Prime]
    (hk : 2 ≤ k) (hr : 2 ≤ r) (hn : 0 < n) (hc : 0 < c) (slack : t+L < T)
    (parts : k ≤ Fintype.card I + 1) (colors : Fintype.card B * T^2 +
      (Fintype.card P * Fintype.card F) * 3 ≤ r)
    (hN : 0 < N) (hm : m ≤ Fintype.card P)
    {e z q p u v R : ℝ} (he : 0 < e) (he' : e < 1/2) (hq : 1 ≤ e*Fintype.card F)
    (floor : (Fintype.card P : ℝ) ≤ (2-e)*m)
    (floor' : (2-e)*m < (Fintype.card P : ℝ)+1)
    (hcut : e*m/2 ≤ c) (hmark : (s : ℝ) ≤ 3*e*m/4)
    (hsize : (g : ℝ) ≤ (2-4*e)*m*Fintype.card F)
    (hz : 0 ≤ z)
    (dirs : (Fintype.card I : ℝ) * exp ((Fintype.card P : ℝ) /
      Fintype.card {a : F // a ≠ 0} * (exp z - 1) - z*(e*m/4)) < 1)
    (hq' : 0 ≤ q)
    (rare : exp ((2*m : ℝ) / Fintype.card F * (exp q - 1) - q*(e*m/2)) ≤ p)
    (samples : (Fintype.card ((I × Supports P m) × Finset (Point P F)) : ℝ) *
        exp (-(N * e^Fintype.card P)) +
      Fintype.card (Finset (Point P F)) * ((Fintype.card (Index I P m N) : ℝ)^L * p^L) < 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (mean : ((m * Fintype.card F : ℕ) : ℝ) / Fintype.card B ≤ (1-u)*t)
    (lossW : ((m * Fintype.card F : ℕ) : ℝ) * (4*a / (Fintype.card B : ℝ)) *
      (exp v-1) - v*(e*m*Fintype.card F) ≤ -R)
    (lossM : (s : ℝ) * (4*a / (Fintype.card B : ℝ)) * (exp v-1) - v*(s-(c : ℝ)) ≤ -R)
    (bucket : (Fintype.card (Index I P m N ⊕ F) : ℝ) *
        ((2:ℝ)^Fintype.card B * exp (-(u^2*((t:ℝ)*a))/2)) +
      (Fintype.card (Checks (Index I P m N) F) : ℝ) * ((2:ℝ)^Fintype.card B * exp (-R)) < 1)
    (rounding : Rounding (Point P F) B (Index I P m N) F (m*Fintype.card F) a T n t L g) :
    ∃ G : Graph k r, G.Spanning ∧ n ≤ G.cost := by
  obtain ⟨d,hd,hdir⟩ := nonzero_directions (I := I) (P := P) (F := F) hz dirs
  obtain ⟨U,hU,huU⟩ := exists_subset_card_eq (s := (univ : Finset P)) (by simpa using hm :
    m ≤ (univ : Finset P).card)
  let A : Supports P m := ⟨U,mem_powersetCard.mpr ⟨hU,huU⟩⟩
  obtain ⟨f,spread,sparse⟩ := sample N L d hd A he he' hq floor' hq' p rare samples
  let W := ordinary d f
  let Y := test A.val (F := F)
  let part (o : Index I P m N) := o.1.1
  have size (i : Index I P m N ⊕ F) : (Mix W Y i).card = m*Fintype.card F := by
    cases i with
    | inl o => exact ordinary_size d f o
    | inr y =>
      change (word U (fun _ => (0:F)) (fun _ => y)).card = _
      rw [Outer.size,huU]
  have pair (o : Index I P m N) (i : Index I P m N ⊕ F)
      (hi : Sum.elim (fun j => part o ≠ part j) (fun _ => True) i) :
      s ≤ (W o ∩ Mix W Y i).card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    cases i with
    | inl j => exact hmark.trans (ordinary_overlap d f floor hdir o j hi).le
    | inr y =>
      have hh : 3*e*m/4 ≤ e*m := by linarith [show 0 ≤ e*m by positivity]
      exact hmark.trans (hh.trans (ordinary_test d f floor hd o A y))
  have hinst : (fun a b : Point P F => instDecidableEqProd a b) =
      fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [hinst] at pair spread sparse
  obtain ⟨b,hw,hy,hsp,hmeet,hcross⟩ :=
    packing (B := B) W Y part size (s := s) (by exact pair) hu hu' hv mean lossW lossM bucket
  let : Nonempty (Fin k) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := Fin k) (β := Option I)
    (by simpa using parts)
  obtain ⟨merge,hmerge⟩ := j.injective.hasLeftInverse
  refine graph_of_rounded (T := T) (h := 2*m) hk hr hn hc slack part
    (fun i => ⟨((i,A),⟨0,hN⟩),rfl⟩) W Y b (col (P := P) (F := F))
    merge hmerge.surjective (fun o => col_inj _ _ _) ?_ (fun _ _ h => test_disjoint A.val h)
    ?_ ?_ hmeet (fun o j' h H J hH hJ =>
      card_pos.mp (hc.trans_le (hcross o j' h H J hH hJ))) ?_
    (rounding W Y b size hw hy)
  · apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith [show 0 ≤ e*m*Fintype.card F by positivity]
  · intro y H hH hcard
    refine (card_le_card ?_).trans (sparse y H hH hcard).le
    intro o ho
    exact mem_filter.mpr ⟨mem_univ _,hcut.trans (Nat.cast_le.mpr (mem_filter.mp ho).2)⟩
  · intro M hM hit o
    have hh (i) : ¬ Disjoint M (ordinary d f i) := by
      rw [disjoint_comm,not_disjoint_iff_nonempty_inter]
      rw [hinst]
      exact hit i
    exact hsp o M (spread M ((Nat.cast_le.mpr hM).trans hsize) hh o)
  · simpa only [Fintype.card_prod] using colors

end
end Gap.Construction
