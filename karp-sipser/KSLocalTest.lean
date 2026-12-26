module

public import KSLocalClean

@[expose] public section

/-! Exact leave-one-star conditional identities for the local tests. -/
namespace KSLocal
open KS KSWarning KSExposure Finset KSRandom KSScalar
noncomputable section
variable {V : Type} {E : V → V → Prop} {i j k : V} {d t K : ℕ}

def orient (b : Bool) (E : V → V → Prop) := if b then rev E else E

theorem orient_rev (b : Bool) (E : V → V → Prop) :
    rev (orient b E) = orient (!b) E := by cases b <;> rfl

theorem orient_drop (b : Bool) (E : V → V → Prop) (i : V) :
    drop (orient b E) i = orient b (drop E i) := by
  cases b
  · rfl
  · exact (drop_rev E i).symm

theorem orient_adj (b : Bool) (E : V → V → Prop) (i j : V) :
    adj (orient b E) i j ↔ adj E i j := by
  cases b
  · rfl
  · exact ⟨Or.symm,Or.symm⟩

theorem orient_safe (b : Bool) (h : safe E d i) : safe (orient b E) d i := by
  cases b
  · exact h
  · intro j hj
    obtain ⟨ne,a⟩ := h j hj.symm
    exact ⟨ne,below_rev a⟩

/-- true counts double hits, false counts no hits. -/
def test (q : Bool) (d : ℕ) (E : V → V → Prop) (i : V) :=
  if q then ∃ x y, x ≠ y ∧ E i x ∧ E i y ∧
    signal d (rev E) x i ∧ signal d (rev E) y i
  else root (d+1) E i

theorem signal_local (away : ¬near E d i k) :
    signal d E i j ↔ signal d (drop E k) i j := by
  apply signal_drop
  · rintro rfl
    exact away (near_refl _ _ _)
  apply below_near
  rintro x nx rfl
  exact away nx

theorem test_local (q : Bool) (away : ¬near E (d+1) i k) :
    test q d E i ↔ test q d (drop E k) i := by
  have ne : i ≠ k := by rintro rfl; exact away (near_refl _ _ _)
  have sub (v : V) (h : E i v) : ¬ near (rev E) d v k :=
    fun n => away ⟨v,.inr (.inl h),near_adj (fun _ _ e => e.symm) n⟩
  have edge (v : V) (h : E i v) : drop E k i v := by
    refine ⟨h,ne,?_⟩
    rintro rfl
    exact sub v h (near_refl _ _ _)
  cases q
  · change root (d+1) E i ↔ root (d+1) (drop E k) i
    rw [root,root,drop_rev]
    exact ⟨fun a v e h => a v e.1 ((signal_local (sub v e.1)).mpr h),
      fun a v e h => a v (edge v e) ((signal_local (sub v e)).mp h)⟩
  · simp only [test,↓reduceIte,drop_rev]
    exact ⟨fun ⟨x,y,n,h,g,a,b⟩ => ⟨x,y,n,edge _ h,edge _ g,
      (signal_local (sub x h)).mp a,(signal_local (sub y g)).mp b⟩,
      fun ⟨x,y,n,h,g,a,b⟩ => ⟨x,y,n,h.1,g.1,
      (signal_local (sub x h.1)).mpr a,(signal_local (sub y g.1)).mpr b⟩⟩

theorem root_local (away : ¬near E d i k) :
    root d E i ↔ root d (drop E k) i := by
  cases d with
  | zero => rfl
  | succ d => exact test_local false away

theorem orient_local {f : (V → V → Prop) → V → Prop}
    (h : ∀ E i k, ¬near E d i k → (f E i ↔ f (drop E k) i)) (b : Bool)
    (away : ¬near E d i k) :
    f (orient b E) i ↔ f (orient b (drop E k)) i := by
  rw [← orient_drop]
  exact h _ _ _ (fun n => away (near_adj (fun u v => (orient_adj b E u v).mp) n))

variable [Fintype V] [DecidableEq V]
local notation "Graph" => Finset (V × V)

def port (b : Bool) (i j : V) : V × V := if b then (j,i) else (i,j)

omit [Fintype V] [DecidableEq V] in
theorem port_inj (b : Bool) (i : V) : Function.Injective (port b i) := by
  cases b <;> intro j k <;> simp [port]

theorem port_star (b : Bool) (i j : V) : port b i j ∈ star i := by cases b <;> simp [port]

omit [Fintype V] [DecidableEq V] in
theorem port_mem (b : Bool) (s : Graph) (i j : V) :
    port b i j ∈ s ↔ orient b (net s) i j := by cases b <;> rfl

theorem mix_mem (b : Bool) (s t : Graph) (i j : V) :
    orient b (net (mix (star i) s t)) i j ↔ port b i j ∈ t := by
  rw [← port_mem,mem_mix,ite_eq_left (port_star b i j)]

theorem mix_signal (b : Bool) (s t : Graph) (i j : V)
    (h : clean K (d+1) (net (mix (star i) s t)) i)
    (e : port b i j ∈ t) :
    signal d (rev (orient b (net (mix (star i) s t)))) j i ↔
    root d (orient (!b) (drop (net s) i)) j := by
  rw [signal_cavity (orient_safe b (clean_safe h)) ((mix_mem _ _ _ _ _).mpr e),
    orient_drop,drop_mix,orient_rev]

open scoped Classical in
def active (f : (V → V → Prop) → V → Prop) (E : V → V → Prop) :=
  univ.filter (f E)

omit [DecidableEq V] in
@[simp] theorem mem_active {f : (V → V → Prop) → V → Prop} :
    i ∈ active f E ↔ f E i := by classical simp [active]

def inputs (b : Bool) (d : ℕ) (s : Graph) (i : V) :=
  (active (root d) (orient (!b) (drop (net s) i))).image (port b i)

theorem inputs_mem {b : Bool} {s : Graph} :
    port b i j ∈ inputs b d s i ↔ root d (orient (!b) (drop (net s) i)) j := by
  simp [inputs, mem_image, (port_inj b i).eq_iff]

def predicts (q : Bool) (A s : Graph) := if q then 2 ≤ (A ∩ s).card else Disjoint A s

def chance (q : Bool) (p : ℝ) (k : ℕ) :=
  if q then 1-(1-p)^k-k*p*(1-p)^(k-1) else (1-p)^k

theorem avg_predicts (q : Bool) (p : ℝ) (A : Graph) :
    avg p (fun s => ind (predicts q A s)) = chance q p A.card := by
  cases q
  · exact avg_zero p A
  · exact avg_two p A

theorem predicts_iff (q b : Bool) (s t : Graph) (i : V)
    (h : clean K (d+1) (net (mix (star i) s t)) i) :
    test q d (orient b (net (mix (star i) s t))) i ↔ predicts q (inputs b d s i) t := by
  cases q
  · change root (d+1) _ i ↔ Disjoint _ _
    rw [root,disjoint_left]
    constructor
    · intro a v hv vt
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact a j ((mix_mem _ _ _ _ _).mpr vt)
        ((mix_signal _ _ _ _ _ h vt).mpr (mem_active.mp hj))
    · intro a j e sig
      have ht := (mix_mem _ _ _ _ _).mp e
      exact a (inputs_mem.mpr ((mix_signal _ _ _ _ _ h ht).mp sig)) ht
  · unfold test predicts
    simp only [↓reduceIte]
    rw [show 2 ≤ (inputs b d s i ∩ t).card ↔ _ from one_lt_card]
    constructor
    · rintro ⟨x,y,ne,ex,ey,mx,my⟩
      have tx := (mix_mem _ _ _ _ _).mp ex
      have ty := (mix_mem _ _ _ _ _).mp ey
      exact ⟨_,mem_inter.mpr ⟨inputs_mem.mpr ((mix_signal _ _ _ _ _ h tx).mp mx),tx⟩,
        _,mem_inter.mpr ⟨inputs_mem.mpr ((mix_signal _ _ _ _ _ h ty).mp my),ty⟩,
        (port_inj _ _).ne ne⟩
    · rintro ⟨a,ha,v,hv,ne⟩
      obtain ⟨xa,ta⟩ := mem_inter.mp ha
      obtain ⟨xv,tv⟩ := mem_inter.mp hv
      obtain ⟨x,hx,rfl⟩ := mem_image.mp xa
      obtain ⟨y,hy,rfl⟩ := mem_image.mp xv
      exact ⟨x,y,fun eq => ne (congrArg _ eq),(mix_mem _ _ _ _ _).mpr ta,
        (mix_mem _ _ _ _ _).mpr tv, (mix_signal _ _ _ _ _ h ta).mpr (mem_active.mp hx),
        (mix_signal _ _ _ _ _ h tv).mpr (mem_active.mp hy)⟩

def flags (q b : Bool) (d : ℕ) (s : Graph) (i : V) :=
  ind (test q d (orient b (net s)) i)

theorem prediction_error {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (K d : ℕ) (q b : Bool) (i : V) :
    avg p (fun s => |avg p (fun t => flags q b d (mix (star i) s t) i)
      - chance q p (inputs b d s i).card|) ≤
    avg p (fun s => bad K (d+1) (net s) i) := by
  conv_rhs => rw [← resample p (star i)]
  apply avg_mono hp hq
  intro s
  rw [← avg_predicts, ← avg_sub]
  refine (abs_avg hp hq _).trans (avg_mono hp hq ?_)
  intro t
  unfold flags bad
  by_cases h : clean K (d+1) (net (mix (star i) s t)) i
  · rw [predicts_iff _ _ _ _ _ h,sub_self,abs_zero]
    exact (ind_bounds _).1
  rw [ind_yes h]
  have a := ind_bounds (test q d (orient b (net (mix (star i) s t))) i)
  have r := ind_bounds (predicts q (inputs b d s i) t)
  rw [abs_le]
  constructor <;> linarith

end
end KSLocal
