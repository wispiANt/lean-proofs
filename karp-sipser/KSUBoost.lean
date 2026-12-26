module
public import KSUPin
public import KSDouble
@[expose] public section

/-! Compare edge additions before and after pinning. A newly added edge
between exposable labels improves the symmetric matching. The loss from
pinning is charged only at labels exposable in the masked graph. -/
namespace Pin
open KS KSRandom Finset KSLocal
noncomputable section
variable {n K : ℕ}

def gap (A B : Finset (Fin n)) (s : Board n) : ℝ :=
  (nu (U.net s) : ℝ) - nu (mask (U.net s) A B)

private theorem mono_nu {E F : Net (Fin n)} (h : ∀ i j, E i j → F i j) : nu E ≤ nu F := by
  obtain ⟨M,m,eq⟩ := maximum E
  rw [← eq]
  exact Matching.le_nu ⟨fun _ e => h _ _ (m.edge _ e),m.left,m.right⟩

theorem gap_bounds (A B : Finset (Fin n)) (ha : A.card ≤ 2*K) (hb : B.card ≤ 2*K) (s : Board n) :
    0 ≤ gap A B s ∧ gap A B s ≤ 4*(K:ℝ) := by
  let E := U.net s
  let H := mask E A B
  let T := D H \ A
  have sub : nbr E T ⊆ nbr H (D H) ∪ B := by
    intro j hj
    obtain ⟨i,hi,e⟩ := mem_nbr.mp hj
    obtain ⟨hd,na⟩ := mem_sdiff.mp hi
    exact mem_union.mpr (or_iff_not_imp_right.mpr fun nb => mem_nbr.mpr ⟨i,hd,e,na,nb⟩)
  have l := (card_le_card sub).trans (card_union_le _ _)
  have d : (D H).card ≤ T.card + A.card :=
    (card_le_card subset_union_left).trans (card_sdiff_add_card (D H) A).ge
  have h := hallBound E T
  have b := deficit H
  have m : nu H ≤ nu E := mono_nu (fun _ _ e => e.1)
  change 0 ≤ (nu E:ℝ) - nu H ∧ (nu E:ℝ) - nu H ≤ _
  refine ⟨sub_nonneg.mpr (Nat.cast_le.mpr m),sub_le_iff_le_add.mpr ?_⟩
  exact_mod_cast (show nu E ≤ 4*K + nu H by omega)

private theorem gain_edge {i j : Fin n} {s : Board n} (h : i ≠ j)
    (u : i ∈ D (U.net s)) (v : j ∈ D (U.net s)) :
    nu (U.net s) + 1 ≤ nu (U.net (insert (U.key i j) s)) := by
  let E := U.net s
  let F := U.net (insert (U.key i j) s)
  have y : j ∈ Y E := by rwa [Y,show rev E = E from U.rev_net _]
  obtain ⟨M,m,eq,fr⟩ := mem_D.mp (up E j u)
  have inc : Matching F M :=
    ⟨fun a ha => ⟨(m.edge a ha).1.1,mem_insert_of_mem (m.edge a ha).1.2⟩,m.left,m.right⟩
  have e : F i j := ⟨h,mem_insert_self _ _⟩
  have t := (inc.addFree e fr (fun a ha => (m.edge a ha).2)).le_nu
  rw [card_insert_of_notMem (fun hn => fr (i,j) hn rfl),eq,mem_y.mp y] at t
  exact t

private theorem gain_lower (s : Board n) (i j : Fin n) :
    ind (i ∈ D (U.net s)) * ind (j ∈ D (U.net s)) ≤
    ind (i=j) + ((nu (U.net (insert (U.key i j) s)):ℝ) - nu (U.net s)) := by
  have inc : nu (U.net s) ≤ nu (U.net (insert (U.key i j) s)) :=
    mono_nu (fun _ _ e => ⟨e.1,mem_insert_of_mem e.2⟩)
  have le : (nu (U.net s):ℝ) ≤ nu (U.net (insert (U.key i j) s)) := Nat.cast_le.mpr inc
  by_cases a : i ∈ D (U.net s)
  swap
  · rw [ind_no a,zero_mul]; exact add_nonneg (ind_bounds _).1 (sub_nonneg.mpr le)
  by_cases b : j ∈ D (U.net s)
  swap
  · rw [ind_no b,mul_zero]; exact add_nonneg (ind_bounds _).1 (sub_nonneg.mpr le)
  rw [ind_yes a,ind_yes b,one_mul]
  by_cases eq : i = j
  · rw [ind_yes eq]; linarith
  rw [ind_no eq,zero_add,le_sub_iff_add_le]
  have t := gain_edge eq a b
  exact_mod_cast (show 1 + nu (U.net s) ≤ nu (U.net (insert (U.key i j) s)) by omega)

private theorem gain_upper (A B : Finset (Fin n)) (s : Board n) (i j : Fin n) :
    let H := mask (U.net s) A B
    (nu (mask (U.net (insert (U.key i j) s)) A B):ℝ) - nu H ≤
      ind (i ∈ D H) + ind (j ∈ D H) := by
  let E := mask (U.net s) A B
  let F := mask (U.net (insert (U.key i j) s)) A B
  let R := if i ∈ D E then {j} else (∅ : Finset (Fin n))
  let T := if j ∈ D E then {i} else (∅ : Finset (Fin n))
  have sub : nbr F (D E) ⊆ (nbr E (D E) ∪ R) ∪ T := by
    intro v hv
    obtain ⟨u,hu,⟨ne,e⟩,a,b⟩ := mem_nbr.mp hv
    rcases mem_insert.mp e with eq | e
    · rcases (URect.key_eq _ _ _ _).mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact mem_union_left _ (mem_union_right _ (by simp [R,hu]))
      exact mem_union_right _ (by simp [T,hu])
    exact mem_union_left _ (mem_union_left _ (mem_nbr.mpr ⟨u,hu,⟨ne,e⟩,a,b⟩))
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := card_union_le (nbr E (D E)) R
  have c := hallBound F (D E)
  have d := deficit E
  have g : (nu F:ℝ) ≤ R.card + (T.card:ℝ) + nu E :=
    by exact_mod_cast (show nu F ≤ R.card + T.card + nu E by omega)
  have er : (R.card:ℝ) = ind (i ∈ D E) := by by_cases h : i ∈ D E <;> simp [R,ind,h]
  have et : (T.card:ℝ) = ind (j ∈ D E) := by by_cases h : j ∈ D E <;> simp [T,ind,h]
  rw [er,et] at g
  exact sub_le_iff_le_add.mpr g

private theorem rev_mask (A B : Finset (Fin n)) (s : Board n) :
    rev (mask (U.net s) A B) = mask (U.net s) B A := by
  funext i j
  have eq : U.net s j i = U.net s i j := congrFun (congrFun (U.rev_net s) i) j
  simp [rev,mask,eq,and_comm]

private theorem sum_in (T L : Finset (Fin n)) :
    ∑ i ∈ L, ind (i ∈ T) = ((T ∩ L).card:ℝ) := by
  have eq : L.filter (fun i => i ∈ T) = T ∩ L := by ext; simp [and_comm]
  calc
    _ = ∑ _i ∈ L.filter (fun i => i ∈ T), (1:ℝ) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : i ∈ T <;> simp [h,ind]
    _ = _ := by simp [eq]

private theorem boost_left (A B L : Finset (Fin n)) (s : Board n) :
    (((D (U.net s) ∩ L).card:ℝ))^2 ≤ (n:ℝ) +
      4*n*(D (mask (U.net s) A B) ∩ L).card +
      ∑ i ∈ L, ∑ j ∈ L, (gap A B (insert (U.key i j) s) - gap A B s) := by
  let E := U.net s
  let H := mask E A B
  let diff (i j : Fin n) := gap A B (insert (U.key i j) s) - gap A B s
  have one (i j : Fin n) : ind (i ∈ D E)*ind (j ∈ D E) ≤
      ind (i=j) + (ind (i ∈ D H) + ind (j ∈ D H)) + diff i j := by
    unfold diff gap H E
    have u := gain_upper A B s i j
    dsimp only at u
    linarith only [u,gain_lower s i j]
  have each (i : Fin n) (hi : i ∈ L) :
      ind (i ∈ D E) * ((D E ∩ L).card:ℝ) ≤
        1 + (ind (i ∈ D H) * L.card + ((D H ∩ L).card:ℝ)) + ∑ j ∈ L, diff i j := by
    have a := sum_le_sum (s:=L) (fun j _ => one i j)
    have q : ∑ j ∈ L, ind (i=j) = 1 := by
      rw [sum_eq_single_of_mem i hi,ind_yes rfl]
      exact fun j _ ne => ind_no ne.symm
    rw [← mul_sum,sum_in,sum_add_distrib,sum_add_distrib,sum_add_distrib,
      q,sum_in,sum_const,nsmul_eq_mul,mul_comm (L.card:ℝ)] at a
    exact a
  have total := sum_le_sum each
  rw [← sum_mul,sum_in,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_mul,sum_in,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at total
  have e : (L.card:ℝ) ≤ n := Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))
  change ((D E ∩ L).card:ℝ)^2 ≤ (n:ℝ) + 4*n*(D H ∩ L).card + ∑ i ∈ L, ∑ j ∈ L, diff i j
  nlinarith only [total,e,mul_le_mul_of_nonneg_right e
    (Nat.cast_nonneg (D H ∩ L).card : (0:ℝ) ≤ _),show (0:ℝ) ≤ n*(D H ∩ L).card by positivity]

theorem boost (A B : Finset (Fin n)) (_ha : A.card ≤ 2*K) (_hb : B.card ≤ 2*K) (s : Board n) :
    let E := U.net s
    let H := mask E A B
    let L := live (core E)
    let d := (D E ∩ L).card
    let b := min (D H ∩ L).card (Y H ∩ L).card
    (d:ℝ)^2 ≤ (n:ℝ) + 4*n*b +
      ∑ i ∈ L, ∑ j ∈ L, (gap A B (insert (U.key i j) s) - gap A B s) := by
  simp only [Y,rev_mask]
  have eq : gap B A = gap A B := by
    funext t
    rw [gap,gap,← rev_mask,nu_rev]
  rcases le_total (D (mask (U.net s) A B) ∩ live (core (U.net s))).card
    (D (mask (U.net s) B A) ∩ live (core (U.net s))).card with l | l
  · rw [min_eq_left l]
    exact boost_left _ _ _ _
  rw [min_eq_right l,← eq]
  exact boost_left _ _ _ _

private theorem boost_small_left (A B : Finset (Fin n)) (ha : A.card ≤ 2*K)
    (s : Board n) (K₀ t : ℕ) :
    let E := U.net s
    let H := mask E A B
    let L := live (core E)
    (D H ∩ L).card + (good E K₀ t).card ≤ (D H).card + 4*K*volume K₀ (2*t+1) := by
  let E := U.net s
  let H := mask E A B
  let L := live (core E)
  let G := good E K₀ t
  let Z := spoiled E K₀ (2*t+1) A
  have sub : G \ Z ⊆ D H \ L := by
    intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    obtain ⟨f,h⟩ := mem_good.mp a
    have cert := robust_cert A B h f (avoid_spoiled b)
    refine mem_sdiff.mpr ⟨mem_D.mpr (full_exposed (t:=t) ?_),?_⟩
    · intro w ew
      obtain ⟨j,ne,e,m⟩ := cert w ew
      exact ⟨j,ne,e,KSExposure.transfer H H _ (fun _ _ e => e) (fun _ _ _ e => e) t j w m⟩
    intro l
    obtain ⟨x,hx⟩ := mem_live.mp l
    exact full_outside (run E).1 (run E).2 f x hx
  have count := card_le_card sub
  have b : Z.card ≤ 4*K*volume K₀ (2*t+1) :=
    (spoiled_le E K₀ (2*t+1) A).trans (Nat.mul_le_mul_right _ (by omega))
  have d : G.card ≤ (G \ Z).card + Z.card :=
    (card_le_card subset_union_left).trans (card_sdiff_add_card G Z).ge
  have e := card_sdiff_add_card_inter (D H) L
  change (D H ∩ L).card + G.card ≤ (D H).card + _
  omega

theorem boost_small (A B : Finset (Fin n)) (ha : A.card ≤ 2*K) (hb : B.card ≤ 2*K)
    (s : Board n) (K₀ t : ℕ) :
    let E := U.net s
    let H := mask E A B
    let L := live (core E)
    let b := min (D H ∩ L).card (Y H ∩ L).card
    b + (good E K₀ t).card ≤ min (D H).card (Y H).card + 4*K*volume K₀ (2*t+1) := by
  have a := boost_small_left A B ha s K₀ t
  have b := boost_small_left B A hb s K₀ t
  simp only [Y,rev_mask] at *
  omega

end
end Pin
