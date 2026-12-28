module

public import Joined.Tree.ActualDesignatedFirstCap

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

/-- A clipped merge tree retains the recipient row index through each
split. Every leaf is one recipient. -/
inductive DesignatedClippedShape : ℕ → Type
  | leaf : DesignatedClippedShape 1
  | split {a b : ℕ} : DesignatedClippedShape a → DesignatedClippedShape b → DesignatedClippedShape (a+b)

def DesignatedClippedShape.fits {b : ℕ} (r : ℕ) : DesignatedClippedShape b → Prop
  | .leaf => 5 ≤ 3*r
  | @DesignatedClippedShape.split a b l s =>
      5*(a+b) ≤ 3*r ∧ a ≤ 4*b ∧ b ≤ 4*a ∧ l.fits r ∧ s.fits r

private theorem DesignatedClippedShape.rows_pos {b : ℕ} (t : DesignatedClippedShape b) : 0 < b := by
  induction t with
  | leaf => decide
  | split l s hl hs => omega

private theorem designated_clipped_notMem_of_row {n a b : ℕ} (R : Fin (a+b) → Row n)
    (hR : Pairwise (fun i j => Disjoint (R i) (R j))) :
    Disjoint (univ.biUnion (fun j => R (Fin.castAdd b j))) (univ.biUnion (fun j => R (Fin.natAdd a j))) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
  have hne : Fin.castAdd b i ≠ Fin.natAdd a j := by
    intro he
    have hh := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at hh
    omega
  exact disjoint_left.mp (hR hne) hi hj

/-- The clipped greedy read never exceeds the actual parent cutoff
before completion. -/
theorem designated_clipped_greedy_le {m N n r a b : ℕ} (A : CompletedOrderData m N n)
    (R : Fin a → Row n) (S : Fin b → Row n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hD : Shifted A.family)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion R ∪ univ.biUnion S))
    (hdis : Disjoint (univ.biUnion R) (univ.biUnion S))
    (hR' : Pairwise (fun i j => Disjoint (R i) (R j)))
    (hS' : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hRt : ∀ i, (R i).card ≤ A.g+A.M) (hSt : ∀ i, (S i).card ≤ A.g+A.M)
    (hrows : 5*(a+b) ≤ 3*r) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (hR : 4*(univ.biUnion R).card ≤ a*A.g) (hS : 4*(univ.biUnion S).card ≤ b*A.g)
    (π : OrderPair m N) :
    let c := designatedClippedGreedy A R S π
    c.1+c.2 ≤ designatedClippedCutoff A (Fin.append R S) π := by
  intro c
  obtain ⟨hc,hpass⟩ := actual_designated_clipped_join A R S hd hsep hD hfree hdis hR' hS'
    hRt hSt hrows hLM hMK hMg hI hO hrg hR hS π
  classical
  unfold designatedClippedCutoff lastPassing
  apply le_max'
  rcases eq_or_lt_of_le (mem_Icc.mp hc).1 with he | he
  · exact mem_insert.mpr (Or.inl he.symm)
  · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioc.mpr ⟨he,(mem_Icc.mp hc).2⟩,hpass⟩)

set_option maxHeartbeats 1000000 in
/-- The sum of designated leaf means reaches the true clipped group
mean with total loss at most (230b²M²/K). Each row has its own
repeat bound, hence every subtree has the required free outside room. -/
theorem designated_clipped_subtree_mean {m N n r b : ℕ} (A : CompletedOrderData m N n)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y) (hD : Shifted A.family)
    (hK : 0 < A.K) (hLM : A.L ≤ A.M) (hMK : 8*A.M ≤ A.K) (hMg : 8*A.M ≤ A.g)
    (hI : r*A.K ≤ m) (hO : 4*(r*A.g) ≤ 5*N) (hrg : 8 ≤ r*A.g)
    (t : DesignatedClippedShape b) (ht : t.fits r) (R : Fin b → Row n)
    (hfree : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion R))
    (hdis : Pairwise (fun i j => Disjoint (R i) (R j))) (hR : ∀ i, 4*(R i).card ≤ A.g) :
    (∑ i, 𝔼 π, (designatedClippedCutoff A (fun _ : Fin 1 => R i) π : ℝ)) ≤
      (𝔼 π, (designatedClippedCutoff A R π : ℝ))+(b : ℝ)^2*(230*(A.M : ℝ)^2/A.K) := by
  induction t with
  | leaf =>
    have hfun : (fun _ : Fin 1 => R 0) = R := funext (fun i => congrArg R (Subsingleton.elim _ _))
    rw [Fin.sum_univ_one,hfun]
    exact le_add_of_nonneg_right (by positivity)
  | @split a b l s ihl ihs =>
    obtain ⟨hrows,hab,hba,hl,hs⟩ := ht
    let V (i : Fin a) := R (Fin.castAdd b i)
    let W (i : Fin b) := R (Fin.natAdd a i)
    have hnorm : Fin.append V W = R := by
      funext j
      exact Fin.addCases (m := a) (n := b) (motive := fun j => Fin.append V W j = R j)
        (fun _ => by simp [V]) (fun _ => by simp [W]) j
    have hU : univ.biUnion V ∪ univ.biUnion W = univ.biUnion R := by
      rw [← appended_recipient_sets,hnorm]
    have hfv : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion V) :=
      hfree.mono_right (hU ▸ subset_union_left)
    have hfw : Disjoint (univ.map A.inside ∪ univ.map A.outside) (univ.biUnion W) :=
      hfree.mono_right (hU ▸ subset_union_right)
    have hv : Pairwise (fun i j => Disjoint (V i) (V j)) :=
      fun _ _ h => hdis (fun he => h (Fin.castAdd_injective a b he))
    have hw : Pairwise (fun i j => Disjoint (W i) (W j)) :=
      fun _ _ h => hdis (fun he => h (Fin.natAdd_injective b a he))
    have hcap {k : ℕ} (F : Fin k → Row n) (hc : ∀ i, 4*(F i).card ≤ A.g) :
        4*(univ.biUnion F).card ≤ k*A.g := by
      calc
        _ ≤ 4*∑ i, (F i).card := Nat.mul_le_mul_left _ (card_biUnion_le (s := univ) (t := F))
        _ = ∑ i, 4*(F i).card := mul_sum ..
        _ ≤ ∑ _ : Fin k, A.g := sum_le_sum fun i _ => hc i
        _ = _ := by simp
    have hV : 4*(univ.biUnion V).card ≤ a*A.g := hcap V (fun i => hR _)
    have hW : 4*(univ.biUnion W).card ≤ b*A.g := hcap W (fun i => hR _)
    have ha := l.rows_pos
    have hb := s.rows_pos
    let e : ℝ := 230*(A.M : ℝ)^2/A.K
    have hmean := actual_designated_clipped_mean A V W hd hsep hD hfv hfw ha hb hK hab hba
      hrows hLM hMK hMg hI hO hrg hV hW
    have hcert := designated_clipped_greedy_le A V W hd hsep hD (hU.symm ▸ hfree)
      (designated_clipped_notMem_of_row R hdis) hv hw
      (fun i => by have := hR (Fin.castAdd b i); dsimp [V]; omega)
      (fun i => by have := hR (Fin.natAdd a i); dsimp [W]; omega)
      hrows hLM hMK hMg hI hO hrg hV hW
    have hparent := expect_le_expect (s := (univ : Finset (OrderPair m N)))
      (fun π _ => (Int.cast_le (R := ℝ)).mpr (hcert π))
    rw [hnorm] at hparent
    have hleft := ihl hl V hfv hv (fun i => hR _)
    have hright := ihs hs W hfw hw (fun i => hR _)
    rw [Fin.sum_univ_add]
    change (∑ i, 𝔼 π, (designatedClippedCutoff A (fun _ : Fin 1 => V i) π : ℝ))+
      (∑ i, 𝔼 π, (designatedClippedCutoff A (fun _ : Fin 1 => W i) π : ℝ)) ≤ _
    have he : 0 ≤ e := by positivity
    have hsq : ((a : ℝ)^2+(b : ℝ)^2+((a+b : ℕ) : ℝ))*e ≤ ((a+b : ℕ) : ℝ)^2*e := by
      apply mul_le_mul_of_nonneg_right _ he
      push_cast
      have h₁ : (1 : ℝ) ≤ a := by exact_mod_cast ha
      have h₂ : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
    change _ ≤ (𝔼 π, (designatedClippedCutoff A R π : ℝ))+((a+b : ℕ) : ℝ)^2*e
    change _ ≤ _+((a+b : ℕ) : ℝ)*e at hmean
    change _ ≤ _+(a : ℝ)^2*e at hleft
    change _ ≤ _+(b : ℝ)^2*e at hright
    linarith only [hleft,hright,hmean,hparent,hsq]

end WindowTree
