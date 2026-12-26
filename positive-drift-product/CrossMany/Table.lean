module
public import CrossMany.Cylinder
public import Unequal.Main
@[expose] public section
noncomputable section
open Finset EF Unequal
namespace CrossMany
variable {r n s t L : ℕ} {p : Fin r → ℝ} {F : Fin r → Family n}

theorem entry_union (hr : 2 ≤ r) {A : Fin r → Family s} (h : Entry t A) :
    UnionBound (s-t) A := by
  intro X hx
  let i : Fin r := ⟨r-1, by omega⟩
  exact (h.2.2 i (by simp [i]; omega) _).mp (hx i) X rfl (fun j _ => hx j)

theorem listed_sound (hr : 2 ≤ r) (hn : t ≤ n) (hp : Valid p)
    {v : ℝ} (h : Listed p t L F v) : Cross t F ∧ score p F = v := by
  rcases h with ⟨d,hd,hm,rfl⟩|⟨s,hs,_,A,ha,rfl,e,he⟩
  · exact ⟨model_cross hn hd hm,model_measure (fun i => (hp i).1) (mem_data.mp hd).2.1 hm⟩
  have eq : F = fun i => expand e (A i) := by
    funext i; ext X; simp [he,pull]
  rw [eq]
  exact ⟨expand_cross e hs (entry_union hr ha),
    prod_congr rfl fun i _ => expand_mass e (A i) (hp i).1⟩

def project (e : Fin s ↪ Fin n) (U : Family n) : Family s :=
  univ.filter fun X => Xᶜ.map e ∈ U

@[simp] theorem project_mem {e : Fin s ↪ Fin n} {U : Family n} {X : PointSet s} :
    X ∈ project e U ↔ Xᶜ.map e ∈ U := by simp [project]

theorem project_union (hr : 2 ≤ r) (e : Fin s ↪ Fin n) (ht : t ≤ s) (h : Cross t F) :
    UnionBound (s-t) (fun i => project e (F i)) := by
  have c : Cross t (fun i => dual (project e (F i))) := by
    intro X hx
    have b := h (fun i => (X i).map e) (fun i => by simpa using hx i)
    rw [← card_map (f := e)]
    apply b.trans
    apply card_le_card
    intro x he
    have m := (mem_filter.mp he).2
    obtain ⟨y,_,rfl⟩ := mem_map.mp (m ⟨0,by omega⟩)
    exact mem_map.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,fun i => by simpa using m i⟩,rfl⟩
  simpa using (cross_iff ht _).mp c

theorem recover (hp : Valid p) (hn : t ≤ n) (hf : Best p t F)
    {e : Fin s ↪ Fin n} (he : univ.map e = support F) (i : Fin r) :
    F i = expand e (project e (F i)) := by
  ext X
  have a : (pull e Xᶜ)ᶜ = pull e X := by ext; simp
  rw [expand_mem,project_mem,a,map_pull,he]
  exact ⟨restrict_support, fun h => increasing hp hn hf i h inter_subset_left⟩

theorem optimal_entry (hr : 2 ≤ r) (hp : Valid p) (hn : t ≤ n) (hf : Best p t F)
    {e : Fin s ↪ Fin n} (he : univ.map e = support F) (hs : t ≤ s) :
    Entry t (fun i => project e (F i)) := by
  let A := fun i => project e (F i)
  have u : UnionBound (s-t) A := project_union hr e hs hf.1
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨X,hx⟩ := rows_nonempty (score_pos hp hn hf) i
    rw [recover hp hn hf he i] at hx
    exact ⟨_,expand_mem.mp hx⟩
  · intro i _ X hx Y h
    exact project_mem.mpr (increasing hp hn hf i (project_mem.mp hx)
      (map_subset_map.mpr (compl_le_compl h)))
  · intro i _ X
    constructor
    · rintro hx Y rfl hy
      apply u
      intro j
      by_cases h : j = i
      · subst j; exact hx
      exact hy j h
    intro hx
    let D := fun j => if j = i then insert X (A j) else A j
    have sub (j) : A j ⊆ D j := by unfold D; split <;> simp
    have ud : UnionBound (s-t) D := by
      intro Y hy
      have hy' (j) (hj : j ≠ i) : Y j ∈ A j := by simpa [D,hj] using hy j
      by_cases h : Y i = X
      · exact hx Y h hy'
      apply u
      intro j
      by_cases hj : j = i
      · subst j; simpa [D,h] using hy i
      exact hy' j hj
    have eq := maximal hp hn hf (expand_cross e hs ud) (fun j => by
      rw [recover hp hn hf he j]
      exact fun _ h => expand_mem.mpr (sub j (expand_mem.mp h)))
    apply project_mem.mpr
    rw [eq,expand_mem]
    have a : pull e (Xᶜ.map e)ᶜ = X := by ext; simp
    simp [a,D]

theorem listed_of_support (hr : 2 ≤ r) (hp : Valid p) (hn : t ≤ n) (hf : Best p t F)
    (hl : (support F).card ≤ L) : Listed p t L F (score p F) := by
  let e := ((support F).orderEmbOfFin rfl).toEmbedding
  have he : univ.map e = support F := map_orderEmbOfFin_univ _ _
  have hs := support_ge hr hp hn hf
  refine Or.inr ⟨_,hs,le_min (card_finset_fin_le _) hl,_,optimal_entry hr hp hn hf he hs,
    ?_,e,?_⟩
  · exact prod_congr rfl fun i _ =>
      (expand_mass e (project e (F i)) (hp i).1).symm.trans
        (congrArg (μ (p i)) (recover hp hn hf he i).symm)
  · intro i X
    conv_lhs => rw [recover hp hn hf he i]
    simp [pull]

theorem best_exists (p : Fin r → ℝ) (hn : t ≤ n) : ∃ F : Fin r → Family n, Best p t F := by
  classical
  let T := (univ : Finset (Fin r → Family n)).filter (Cross t)
  have c : Cross t (fun _ : Fin r => ({univ} : Family n)) := by
    intro X hx
    have h (i) : X i = univ := mem_singleton.mp (hx i)
    simpa [h] using hn
  obtain ⟨F,hF,h⟩ := exists_max_image T (score p) ⟨_,mem_filter.mpr ⟨mem_univ _,c⟩⟩
  exact ⟨F,(mem_filter.mp hF).2,fun G hg => h G (mem_filter.mpr ⟨mem_univ _,hg⟩)⟩

theorem formula_of_bound (hr : 2 ≤ r) (hn : t ≤ n) (hp : Valid p)
    (bound : ∀ F : Fin r → Family n, Best p t F → ¬ IsBlock t F → (support F).card ≤ L) :
    (∀ F : Fin r → Family n, ∀ v, Listed p t L F v → Cross t F ∧ score p F = v) ∧
    ∃ M : ℝ, (∃ F : Fin r → Family n, Listed p t L F M) ∧
      ∀ F : Fin r → Family n, (Cross t F → score p F ≤ M) ∧ (Best p t F ↔ Listed p t L F M) := by
  have all (F : Fin r → Family n) (h : Best p t F) : Listed p t L F (score p F) := by
    by_cases b : IsBlock t F
    · obtain ⟨d,hd,m⟩ := b
      exact Or.inl ⟨d,hd,m,(model_measure (fun i => (hp i).1) (mem_data.mp hd).2.1 m).symm⟩
    exact listed_of_support hr hp hn h (bound F h b)
  obtain ⟨G,hg⟩ := best_exists p hn
  refine ⟨fun _ _ => listed_sound hr hn hp, score p G,⟨G,all G hg⟩,
    fun F => ⟨hg.2 F,fun h => ?_,fun h => ?_⟩⟩
  · rw [← le_antisymm (hg.2 F h.1) (h.2 G hg.1)]
    exact all F h
  · obtain ⟨c,e⟩ := listed_sound hr hn hp h
    exact ⟨c,fun U hu => (hg.2 U hu).trans_eq e.symm⟩

theorem table_from_theorem_one (h : TheoremOne) : Formula := by
  intro r n t hr ht hn ε he p hp hd
  exact formula_of_bound hr hn hp fun F hf =>
    ((h r n t hr ht hn ε he p hp hd).1 F hf).2

/-- A finite table valid at each input, independently of large-t rigidity. -/
theorem input_table {ε : ℝ} (hr : 2 ≤ r) (ht : 1 ≤ t) (hn : t ≤ n)
    (he : 0 < ε) (hp : Valid p) (hd : ε ≤ drift p) :
    ∃ M : ℝ, (∃ F : Fin r → Family n, Listed p t (H r ε*t) F M) ∧
      ∀ F : Fin r → Family n, (Cross t F → score p F ≤ M) ∧
        (Best p t F ↔ Listed p t (H r ε*t) F M) :=
  (formula_of_bound hr hn hp (L := H r ε*t)
    (fun _ hf _ => (support_lt_Ht hr ht hn he hp hd hf).le)).2
end CrossMany
