module
public import KSLocalMoment
public import KSU

@[expose] public section
/-!
Local limits in the symmetric model. The exploration in the full directed
board dominates every exploration in the retained undirected graph. On a
clean exploration the diagonal coin is zero. We can therefore use all n
incident coins, including the diagonal, in the binomial predictor.
-/
namespace ULocal
open KS KSWarning KSExposure KSRandom Finset KSLocal KSScalar KSApprox Topology
noncomputable section
variable {V : Type} [Fintype V] [LinearOrder V] {K d : ℕ} {p c ε δ : ℝ}
local notation "Graph" => Finset (V × V)

omit [Fintype V] in
theorem key_cases (i j : V) : U.key i j = (i,j) ∨ U.key i j = (j,i) := by
  rcases le_total i j with h | h
  · exact Or.inl (by simp [U.key,min_eq_left h,max_eq_right h])
  · exact Or.inr (by simp [U.key,min_eq_right h,max_eq_left h])

omit [Fintype V] in
theorem key_inj (i : V) : Function.Injective (U.key i) := by
  intro j k e
  rcases key_cases i j with h | h <;> rcases key_cases i k with k' | k' <;> grind

omit [Fintype V] in
theorem adj_sub (s : Graph) (i j : V) : adj (U.net s) i j → adj (net s) i j := by
  intro a
  have e := (a.elim id (U.sym s j i)).2
  rcases key_cases i j with h | h <;> rw [h] at e
  · exact .inl e
  · exact .inr e

omit [LinearOrder V] in
theorem clean_adj {E F : V → V → Prop} {i : V}
    (sub : ∀ u v, adj E u v → adj F u v) (h : clean K d F i) : clean K d E i := by
  induction d generalizing E F i with
  | zero =>
    exact le_trans (card_le_card (fun a ha =>
      mem_neigh.mpr (sub _ _ (mem_neigh.mp ha)))) h
  | succ d ih =>
    have ds : ∀ a b, adj (drop E i) a b → adj (drop F i) a b := by
      intro a b e
      rcases e with e | e
      · exact (sub a b (.inl e.1)).imp (fun t => ⟨t,e.2⟩) (fun t => ⟨t,e.2.symm⟩)
      · exact (sub a b (.inr e.1)).imp (fun t => ⟨t,e.2.symm⟩) (fun t => ⟨t,e.2⟩)
    exact ⟨le_trans (card_le_card (fun a ha => mem_neigh.mpr (sub _ _ (mem_neigh.mp ha)))) h.1,
      fun e => h.2.1 ((sub _ _ (.inl e)).elim id id),fun a ha => ih ds (h.2.2.1 a (sub _ _ ha)),
      fun a ha b hb n => h.2.2.2 a (sub _ _ ha) b (sub _ _ hb) (near_adj ds n)⟩

theorem drop_ustar (s : Graph) (i : V) : U.net (s \ star i) = drop (U.net s) i := by
  funext j k
  rcases key_cases j k with h | h <;> simp [U.net,drop,h,not_or,and_assoc,and_left_comm,and_comm]

theorem drop_umix (i : V) (s t : Graph) :
    drop (U.net (mix (star i) s t)) i = drop (U.net s) i := by
  rw [← drop_ustar, ← drop_ustar]
  congr 1
  ext e
  by_cases h : e ∈ star i <;> simp only [mem_sdiff,mem_mix,h] <;> simp

variable {s t : Finset (V × V)} {i j : V}

theorem mix_key (h : clean K (d+1) (net (mix (star i) s t)) i) :
    U.net (mix (star i) s t) i j ↔ U.key i j ∈ t := by
  have hs : U.key i j ∈ star i := by rcases key_cases i j with a | a <;> simp [a]
  rw [U.net,mem_mix,ite_eq_left hs]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  rintro rfl
  apply h.2.1
  simpa [net,U.key] using (show U.key i i ∈ mix (star i) s t from by
    rw [mem_mix,ite_eq_left hs]; exact e)

theorem signal_key (h : clean K (d+1) (net (mix (star i) s t)) i)
    (e : U.key i j ∈ t) :
    signal d (rev (U.net (mix (star i) s t))) j i ↔
    root d (U.net (s \ star i)) j := by
  rw [signal_cavity (clean_safe (clean_adj (adj_sub _) h)) ((mix_key h).mpr e),
    drop_umix,drop_rev,U.rev_net,drop_ustar]

def keys (d : ℕ) (s : Graph) (i : V) :=
  (active (root d) (U.net (s \ star i))).image (U.key i)

theorem keys_mem :
    U.key i j ∈ keys d s i ↔ root d (U.net (s \ star i)) j := by
  simp [keys,mem_image,(key_inj i).eq_iff]

theorem key_iff (q : Bool) (h : clean K (d+1) (net (mix (star i) s t)) i) :
    test q d (U.net (mix (star i) s t)) i ↔ predicts q (keys d s i) t := by
  cases q
  · change root (d+1) _ i ↔ Disjoint _ _
    rw [root,disjoint_left]
    constructor
    · intro a v hv vt
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact a j ((mix_key h).mpr vt)
        ((signal_key h vt).mpr (mem_active.mp hj))
    · intro a j e sig
      have ht := (mix_key h).mp e
      exact a (keys_mem.mpr ((signal_key h ht).mp sig)) ht
  · unfold test predicts
    simp only [↓reduceIte]
    rw [show 2 ≤ (keys d s i ∩ t).card ↔ _ from one_lt_card]
    constructor
    · rintro ⟨x,y,ne,ex,ey,mx,my⟩
      have tx := (mix_key h).mp ex
      have ty := (mix_key h).mp ey
      exact ⟨_,mem_inter.mpr ⟨keys_mem.mpr ((signal_key h tx).mp mx),tx⟩,
        _,mem_inter.mpr ⟨keys_mem.mpr ((signal_key h ty).mp my),ty⟩,
        (key_inj _).ne ne⟩
    · rintro ⟨a,ha,v,hv,ne⟩
      obtain ⟨xa,ta⟩ := mem_inter.mp ha
      obtain ⟨xv,tv⟩ := mem_inter.mp hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp xa
      obtain ⟨y,hy,rfl⟩ := mem_image.mp xv
      exact ⟨x,y,fun eq => ne (congrArg _ eq),(mix_key h).mpr ta,
        (mix_key h).mpr tv, (signal_key h ta).mpr (mem_active.mp hx),
        (signal_key h tv).mpr (mem_active.mp hy)⟩

theorem key_error {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (K d : ℕ) (q : Bool) (i : V) :
    avg p (fun s => |avg p (fun t => ind (test q d (U.net (mix (star i) s t)) i))
      - chance q p (keys d s i).card|) ≤
    avg p (fun s => bad K (d+1) (net s) i) := by
  conv_rhs => rw [← resample p (star i)]
  apply avg_mono hp hq
  intro s
  rw [← avg_predicts, ← avg_sub]
  refine (abs_avg hp hq _).trans (avg_mono hp hq ?_)
  intro t
  unfold bad
  by_cases h : clean K (d+1) (net (mix (star i) s t)) i
  · rw [key_iff _ h,sub_self,abs_zero]
    exact (ind_bounds _).1
  rw [ind_yes h]
  exact unit_abs (ind_bounds _) (ind_bounds _)

def liftTest (f : (V → V → Prop) → V → Prop) (E : V → V → Prop) :=
  f (fun i j => i ≠ j ∧ E (U.key i j).1 (U.key i j).2)

omit [Fintype V] in
theorem lift_local (f : (V → V → Prop) → V → Prop)
    (h : ∀ (E : V → V → Prop) i k, ¬near E d i k → (f E i ↔ f (drop E k) i))
    (E : V → V → Prop) (i k : V) (hn : ¬near E d i k) :
    liftTest f E i ↔ liftTest f (drop E k) i := by
  let F := fun i j => i ≠ j ∧ E (U.key i j).1 (U.key i j).2
  have sub : ∀ u v, adj F u v → adj E u v := by
    intro u v
    simp only [F,adj]
    rw [U.key_comm v u]
    rcases key_cases u v with h | h <;> simp [h] <;> tauto
  have eq : (fun i j => i ≠ j ∧ drop E k (U.key i j).1 (U.key i j).2) = drop F k := by
    funext a b
    rcases key_cases a b with g | g <;> simp [F,drop,g,and_assoc,and_left_comm,and_comm]
  unfold liftTest
  rw [eq]
  exact h F _ _ (fun n => hn (near_adj sub n))

theorem keys_card (d : ℕ) (s : Graph) (i : V) :
    (keys d s i).card = count (liftTest (root d)) (s \ star i) := by
  rw [keys,card_image_of_injective _ (key_inj i)]
  rfl

end
end ULocal
