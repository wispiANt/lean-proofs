module

public import KSBasic
public import KSWarning

@[expose] public section

/-! Exposable vertices in finite bipartite graphs. A maximum matching determines
a tight Hall set by elementary edge exchange, without invoking Hall's theorem. -/
namespace KS
open Finset
variable {L R : Type} {E : L → R → Prop} {M N : Finset (L × R)}

theorem Matching.addFree [DecidableEq L] [DecidableEq R] (h : Matching E N)
    {x : L} {v : R} (e : E x v) (hx : ∀ a ∈ N, a.1 ≠ x) (hv : ∀ a ∈ N, a.2 ≠ v) :
    Matching E (insert (x,v) N) := by
  constructor
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact e
    · exact h.edge a ha
  · intro a ha b hb eq
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · rfl
    · exact (hx b hb eq.symm).elim
    · exact (hx a ha eq).elim
    · exact h.left a ha b hb eq
  · intro a ha b hb eq
    rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
    · rfl
    · exact (hv b hb eq.symm).elim
    · exact (hv a ha eq).elim
    · exact h.right a ha b hb eq

variable [Fintype L] [Fintype R]

/-- Changes from M are confined to the rows S, and use no new columns. -/
private def Reach (E : L → R → Prop) (M : Finset (L × R)) (S : Finset L) (x : L) :=
  ∃ N, Matching E N ∧ N.card = nu E ∧ (∀ a ∈ N, a.1 ≠ x) ∧
    (∀ a ∈ M, a.1 ∉ S → a ∈ N) ∧ (∀ a ∈ N, ∃ b ∈ M, b.2 = a.2)

private theorem Reach.exposed {S : Finset L} {x : L} (h : Reach E M S x) :
    Exposed E x := by
  obtain ⟨N, m, n, f, _⟩ := h
  exact ⟨N, m, n, f⟩

variable [DecidableEq L] [DecidableEq R]

private theorem Reach.swap {S : Finset L} {x : L} (h : Reach E M S x)
    (hx : x ∈ S) {a : L × R} (ha : a ∈ M) (out : a.1 ∉ S) (e : E x a.2) :
    Reach E M (insert a.1 S) a.1 := by
  obtain ⟨N, m, n, f, keep, cols⟩ := h
  have an := keep a ha out
  have sub := erase_subset a N
  have m' : Matching E (N.erase a) :=
    ⟨fun b hb => m.edge b (sub hb), fun b hb c hc => m.left b (sub hb) c (sub hc),
      fun b hb c hc => m.right b (sub hb) c (sub hc)⟩
  have free : ∀ b ∈ N.erase a, b.2 ≠ a.2 :=
    fun b hb eq => (mem_erase.mp hb).1 (m.right b (sub hb) a an eq)
  have missing : (x,a.2) ∉ N.erase a := fun h' => f _ (sub h') rfl
  refine ⟨insert (x,a.2) (N.erase a), m'.addFree e (fun b hb => f b (sub hb)) free,
    ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem missing, card_erase_add_one an, n]
  · intro b hb eq
    rcases mem_insert.mp hb with rfl | hb
    · exact out (eq ▸ hx)
    · exact (mem_erase.mp hb).1 (m.left b (sub hb) a an eq)
  · intro b hb hb'
    refine mem_insert_of_mem (mem_erase.mpr ⟨?_,keep b hb (fun hs => hb' (mem_insert_of_mem hs))⟩)
    rintro rfl
    exact hb' (mem_insert_self _ _)
  · intro b hb
    rcases mem_insert.mp hb with rfl | hb
    · exact ⟨a,ha,rfl⟩
    · exact cols b (sub hb)

private theorem Reach.column {S : Finset L} {x : L} {v : R}
    (h : Reach E M S x) (e : E x v) : ∃ a ∈ M, a.2 = v := by
  obtain ⟨N, m, n, f, _, cols⟩ := h
  by_contra bad
  have free : ∀ b ∈ N, b.2 ≠ v := by
    intro b hb eq
    obtain ⟨a,ha,ab⟩ := cols b hb
    exact bad ⟨a,ha,ab.trans eq⟩
  have this := (m.addFree e f free).le_nu
  rw [card_insert_of_notMem (show (x,v) ∉ N from fun hb => f _ hb rfl), n] at this
  omega

omit [DecidableEq R] in
private theorem maxReach (E : L → R → Prop) (M : Finset (L × R)) :
    ∃ S : Finset L, (∀ x ∈ S, Reach E M S x) ∧
      (∀ y, Reach E M (insert y S) y → y ∈ S) := by
  classical
  let A := (univ : Finset L).powerset.filter (fun S => ∀ x ∈ S, Reach E M S x)
  have good (S : Finset L) : S ∈ A ↔ ∀ x ∈ S, Reach E M S x := by simp [A]
  obtain ⟨S,hs,hmax⟩ := exists_max_image A Finset.card ⟨∅,(good _).mpr (by simp)⟩
  refine ⟨S,(good _).mp hs,?_⟩
  intro y hy
  by_contra out
  have grow : insert y S ∈ A := by
    apply (good _).mpr
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hy
    obtain ⟨N,m,n,f,k,c⟩ := (good _).mp hs x hx
    exact ⟨N,m,n,f,fun a ha na => k a ha (fun h => na (mem_insert_of_mem h)),c⟩
  have bad := hmax _ grow
  rw [card_insert_of_notMem out] at bad
  omega

private def inside (N : Finset (L × R)) (S : Finset L) : Finset R :=
  (N.filter (fun a => a.1 ∈ S)).image Prod.snd

private def outside (N : Finset (L × R)) (S : Finset L) : Finset L :=
  (N.filter (fun a => a.1 ∉ S)).image Prod.fst

omit [Fintype L] [Fintype R] in
private theorem splitCount (m : Matching E N) (S : Finset L) :
    (inside N S).card + (outside N S).card = N.card := by
  unfold inside outside
  rw [card_image_of_injOn, card_image_of_injOn]
  · exact card_filter_add_card_filter_not _
  · exact fun a ha b hb => m.left _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  · exact fun a ha b hb => m.right _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1

omit [Fintype L] [Fintype R] [DecidableEq R] in
private theorem outSub (N : Finset (L × R)) (S : Finset L) [Fintype L] :
    outside N S ⊆ univ \ S := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩

omit [Fintype L] in
private theorem inSub (m : Matching E N) (S : Finset L) :
    inside N S ⊆ nbr E S := by
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨an,as⟩ := mem_filter.mp ha
  exact mem_nbr.mpr ⟨_,as,m.edge _ an⟩

private theorem coverage (m : Matching E M) (num : M.card = nu E) :
    outside M (D E) = univ \ D E ∧ inside M (D E) = nbr E (D E) := by
  obtain ⟨S,r,maximal⟩ := maxReach E M
  have outer : outside M S = univ \ S := by
    refine Subset.antisymm (outSub _ _) ?_
    intro x hx
    have nx := (mem_sdiff.mp hx).2
    by_cases hit : ∃ a ∈ M, a.1 = x
    · obtain ⟨a,ha,rfl⟩ := hit
      exact mem_image.mpr ⟨a, mem_filter.mpr ⟨ha,nx⟩,rfl⟩
    exact (nx (maximal x ⟨M,m,num,fun a ha eq => hit ⟨a,ha,eq⟩,
      fun _ ha _ => ha, fun a ha => ⟨a,ha,rfl⟩⟩)).elim
  have inner : inside M S = nbr E S := by
    refine Subset.antisymm (inSub m _) ?_
    intro v hv
    obtain ⟨x,hx,e⟩ := mem_nbr.mp hv
    obtain ⟨a,ha,rfl⟩ := (r x hx).column e
    refine mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,?_⟩,rfl⟩
    by_contra out
    exact out (maximal _ ((r x hx).swap hx ha out e))
  have eq : D E = S := by
    refine Subset.antisymm ?_ (fun x hx => mem_D.mpr (r x hx).exposed)
    intro x hx
    obtain ⟨N, n, sz, free⟩ := mem_D.mp hx
    have a := splitCount m S
    rw [inner, outer, num] at a
    have b := splitCount n S
    have c := card_le_card (inSub n S)
    have full : outside N S = univ \ S :=
      eq_of_subset_of_card_le (outSub _ _) (by omega)
    by_contra out
    have mem : x ∈ outside N S := full.symm ▸ mem_sdiff.mpr ⟨mem_univ _,out⟩
    obtain ⟨e,he,ex⟩ := mem_image.mp mem
    exact free e (mem_filter.mp he).1 ex
  rw [eq]
  exact ⟨outer,inner⟩

omit [DecidableEq L] [DecidableEq R] in
/-- Every set of left vertices witnesses a lower bound on the number left unmatched. -/
theorem hallBound (E : L → R → Prop) (S : Finset L) :
    S.card + nu E ≤ Fintype.card L + (nbr E S).card := by
  classical
  obtain ⟨M,m,num⟩ := maximum E
  have a := splitCount m S
  have b := card_le_card (inSub m S)
  have c := card_le_card (outSub M S)
  have d := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at d
  omega

omit [DecidableEq L] [DecidableEq R] in
/-- The full set of exposable vertices attains equality in the Hall bound. -/
theorem deficit (E : L → R → Prop) :
    (D E).card + nu E = Fintype.card L + (nbr E (D E)).card := by
  classical
  obtain ⟨M,m,num⟩ := maximum E
  obtain ⟨outer,inner⟩ := coverage m num
  have a := splitCount m (D E)
  rw [inner,outer,num] at a
  have b := card_sdiff_add_card_eq_card (subset_univ (D E))
  rw [card_univ] at b
  omega

omit [DecidableEq L] [DecidableEq R] in
/-- The partner of a nonexposable row in a maximum matching has no
exposable neighbours. -/
theorem Matching.locked (m : Matching E M) (num : M.card = nu E) :
    KSWarning.Locked E (Exposed E) (fun i j => (i,j) ∈ M) := by
  classical
  obtain ⟨outer,inner⟩ := coverage m num
  intro x nx
  have hx : x ∈ outside M (D E) := by
    rw [outer]
    exact mem_sdiff.mpr ⟨mem_univ _,fun hx => nx (mem_D.mp hx)⟩
  obtain ⟨⟨u,v⟩,h,rfl⟩ := mem_image.mp hx
  have hm := (mem_filter.mp h).1
  refine ⟨v,m.edge _ hm,hm,?_⟩
  intro y ne e
  refine ⟨?_,fun hy => ne (congrArg Prod.fst (m.right _ hy _ hm rfl))⟩
  intro hy
  have hv : v ∈ inside M (D E) := by
    rw [inner]
    exact mem_nbr.mpr ⟨y,mem_D.mpr hy,e⟩
  obtain ⟨a,ha,av⟩ := mem_image.mp hv
  have eq := m.right a (mem_filter.mp ha).1 _ hm av
  subst a
  exact nx (mem_D.mp (mem_filter.mp ha).2)

omit [DecidableEq L] [DecidableEq R] in
theorem locked (E : L → R → Prop) :
    ∃ M, KSWarning.Locked E (Exposed E) M := by
  obtain ⟨M,m,num⟩ := maximum E
  exact ⟨_,m.locked num⟩

omit [DecidableEq L] [DecidableEq R] in
theorem full_exposed {x : L} {t : ℕ} (h : KSWarning.full E t x) :
    Exposed E x := by
  obtain ⟨M,hm⟩ := locked E
  exact (KSWarning.certificate E _ M hm (fun _ => False)
    (fun _ _ _ no => no.elim) t x h).1

#print axioms deficit
#print axioms locked
#print axioms full_exposed

omit [DecidableEq L] [DecidableEq R] in
/-- Exposable vertices form the least Hall set attaining equality. -/
theorem D_subset_tight {S : Finset L}
    (tight : S.card + nu E = Fintype.card L + (nbr E S).card) :
    D E ⊆ S := by
  classical
  intro x hx
  obtain ⟨N, n, sz, free⟩ := mem_D.mp hx
  have a := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at a
  have b := splitCount n S
  have c := card_le_card (inSub n S)
  have full : outside N S = univ \ S :=
    eq_of_subset_of_card_le (outSub _ _) (by omega)
  by_contra out
  have mem : x ∈ outside N S := full.symm ▸ mem_sdiff.mpr ⟨mem_univ _,out⟩
  obtain ⟨e,he,ex⟩ := mem_image.mp mem
  exact free e (mem_filter.mp he).1 ex

end KS
