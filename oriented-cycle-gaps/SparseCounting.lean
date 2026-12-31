module

public import Bounded

@[expose] public section

/-! The sparse counting estimate. Eliminate internal vertices of two paths,
keeping one factor bounded by one on each side of the split. -/
namespace YK3.Transfer
open Finset
open scoped Classical
noncomputable section
namespace Paths

variable {k : ℕ} {T : Type} [Fintype T] [Nonempty T]

private lemma resample (i : Fin k) (F : (Fin k → T) → ℝ) :
    avg F = avg (fun t => avg (fun x => F (Function.update t i x))) := by
  let swap (p : (Fin k → T) × T) := (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨t,x⟩
    simp [swap]
  have eq := Equiv.sum_comp (Equiv.mk swap swap inv inv)
    (fun p : (Fin k → T) × T => F p.1)
  change (∑ p : (Fin k → T) × T, F (Function.update p.1 i p.2)) = _ at eq
  rw [← univ_product_univ, sum_product, sum_product] at eq
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at eq
  unfold avg
  rw [← sum_div, eq, mul_div_cancel_left₀ _ (by positivity : (Fintype.card T : ℝ) ≠ 0)]

private lemma avg_mono {u v : T → ℝ} (h : ∀ x, u x ≤ v x) : avg u ≤ avg v :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

private lemma avg_nn {u : T → ℝ} (h : ∀ x, 0 ≤ u x) : 0 ≤ avg u :=
  div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

private def join (U V : T × T → ℝ) (z : T × T) :=
  avg (fun x => U (z.1,x) * V (x,z.2))

private def path (r : ℕ → Fin k) (w : ℕ → T × T → ℝ) (n : ℕ) (t : Fin k → T) :=
  ∏ a ∈ range n, w a (t (r a), t (r (a+1)))

private def Row (U : T × T → ℝ) (C : ℝ) :=
  ∀ x, (∑ y, U (x,y)) ≤ C * Fintype.card T

private def Col (U : T × T → ℝ) :=
  ∀ y, (∑ x, U (x,y)) ≤ 2 * Fintype.card T

private lemma combine {U V : T × T → ℝ} {C : ℝ} (hU : ∀ z, 0 ≤ U z)
    (hr : Row U C) (hv : Row V 2) :
    Row (join U V) (C * 2) := by
  intro x
  change (∑ y, avg (fun z => U (x,z) * V (z,y))) ≤ _
  rw [← avg_sum univ (fun z y => U (x,z) * V (z,y))]
  simp_rw [← mul_sum]
  refine (avg_mono (v := fun z => U (x,z) * (2 * Fintype.card T))
    (fun z => mul_le_mul_of_nonneg_left (hv z) (hU _))).trans ?_
  rw [avg, ← sum_mul, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (hr x)
    (by positivity : (0 : ℝ) ≤ 2 * Fintype.card T)]

private lemma collapse (r : ℕ → Fin k) (w : ℕ → T × T → ℝ)
    (hn : ∀ a z, 0 ≤ w a z) (hr : ∀ a, Row (w a) 2) (hc : ∀ a, Col (w a))
    (n : ℕ) (hp : 0 < n) (hi : ∀ a b, a ≤ n → b ≤ n → r a = r b → a = b) :
    ∃ U : T × T → ℝ, (∀ z, 0 ≤ U z) ∧ Row U (2^n) ∧
      ((∃ a < n, ∀ z, w a z ≤ 1) → ∀ z, U z ≤ 2^(n-1)) ∧
      ∀ F : (Fin k → T) → ℝ,
        (∀ a, 0 < a → a < n → ∀ t x, F (Function.update t (r a) x) = F t) →
        avg (fun t => path r w n t * F t) =
          avg (fun t => U (t (r 0), t (r n)) * F t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      refine ⟨w 0, hn 0, by simpa using hr 0, ?_, ?_⟩
      · rintro ⟨a,ha,hs⟩ z
        rw [show a = 0 by omega] at hs
        simpa using hs z
      intro F _
      simp [path]
    obtain ⟨U,hU,hR,hB,H⟩ := ih (by omega) (fun a b ha hb => hi a b (by omega) (by omega))
    refine ⟨join U (w n), fun z => avg_nn (fun x => mul_nonneg (hU _) (hn n _)),
      by rw [pow_succ]; exact combine hU hR (hr n),?_,?_⟩
    · rintro ⟨a,ha,hs⟩ z
      rw [Nat.add_sub_cancel]
      unfold join
      by_cases he : a = n
      · subst a
        refine (avg_mono (v := fun x => U (z.1,x)) (fun x =>
          mul_le_of_le_one_right (hU _) (hs _))).trans ?_
        exact (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card T)).mpr (hR _)
      have hb := hB ⟨a,by omega,hs⟩
      refine (avg_mono (v := fun x => 2^(n-1) * w n (x,z.2))
        (fun x => mul_le_mul_of_nonneg_right (hb _) (hn n _))).trans ?_
      rw [avg_mul]
      have hc' : avg (fun x => w n (x,z.2)) ≤ 2 :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card T)).mpr (hc n _)
      exact (mul_le_mul_of_nonneg_left hc' (by positivity : (0 : ℝ) ≤ 2^(n-1))).trans_eq
        (by rw [← pow_succ,Nat.sub_add_cancel (by omega)])
    intro F hF
    let G := fun t : Fin k → T => w n (t (r n), t (r (n+1))) * F t
    have hg : ∀ a, 0 < a → a < n → ∀ t x, G (Function.update t (r a) x) = G t := by
      intro a ha hb t x
      have h1 : r n ≠ r a := fun e => by have := hi n a (by omega) (by omega) e; omega
      have h2 : r (n+1) ≠ r a := fun e => by have := hi _ _ le_rfl (by omega) e; omega
      simp [G,h1,h2,hF a ha (by omega)]
    have eq : (fun t => path r w (n+1) t * F t) = (fun t => path r w n t * G t) := by
      funext t
      simp only [path,G,prod_range_succ,mul_assoc]
    rw [eq,H G hg,resample (r n)]
    apply congrArg avg
    funext t
    have h1 : r 0 ≠ r n := fun e => by have := hi _ _ (by omega) (by omega) e; omega
    have h2 : r (n+1) ≠ r n := fun e => by have := hi _ _ le_rfl (by omega) e; omega
    simp only [G,hF n (by omega) (by omega),Function.update_self,Function.update_of_ne h1,
      Function.update_of_ne h2,join]
    simp only [avg, ← mul_assoc, ← sum_mul, div_mul_eq_mul_div]

private def replacePair (i j : Fin k) (s : Fin k → T) (p : T × T) (l : Fin k) :=
  if l = i then p.1 else if l = j then p.2 else s l

private lemma swap_bound {i j : Fin k} (hij : j ≠ i) (F : (Fin k → T) → ℝ) (D : ℝ)
    (h : ∀ s, |∑ p, F (replacePair i j s p)| ≤ D * Fintype.card (T × T)) :
    |avg F| ≤ D := by
  let swap (p : (Fin k → T) × (T × T)) := (replacePair i j p.1 p.2, (p.1 i, p.1 j))
  have inv : Function.Involutive swap := by
    rintro ⟨s, x, y⟩
    apply Prod.ext
    · funext v
      by_cases hi : v = i <;> by_cases hj : v = j <;> simp_all [swap,replacePair]
    · simp [swap,replacePair,hij]
  have eq := Equiv.sum_comp (Equiv.mk swap swap inv inv)
    (fun p : (Fin k → T) × (T × T) => F p.1)
  change (∑ p : (Fin k → T) × (T × T), F (replacePair i j p.1 p.2)) = _ at eq
  rw [← univ_product_univ, sum_product, sum_product] at eq
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at eq
  have H := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun s _ => h s)
  rw [eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card (T × T)),
    sum_const,card_univ,nsmul_eq_mul] at H
  rw [avg,abs_div, abs_of_pos (by positivity : (0 : ℝ) < Fintype.card (Fin k → T))]
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card (T × T))
  linarith only [H]


private lemma split_bound (r : ℕ → Fin k) (w : ℕ → T × T → ℝ)
    (hn : ∀ a z, 0 ≤ w a z) (hr : ∀ a, Row (w a) 2) (hc : ∀ a, Col (w a))
    (n m : ℕ) (hp : 0 < n) (hq : 0 < m)
    (hi : ∀ a b, a ≤ n+m → b ≤ n+m → r a = r b → a = b)
    (hl : ∃ a < n, ∀ z, w a z ≤ 1)
    (ht : ∃ b < m, ∀ z, w (n+b) z ≤ 1)
    {η : ℝ} (d : T × T → ℝ) (hd : Cut.Bound d η) :
    |avg (fun t : Fin k → T => d (t (r (n+m)), t (r 0)) * path r w (n+m) t)| ≤
      2^(n+m-2) * η := by
  let r' (a : ℕ) := r (n+a)
  let w' (a : ℕ) := w (n+a)
  obtain ⟨U,hU,_,hu,H⟩ := collapse r w hn hr hc n hp
    (fun a b ha hb => hi a b (by omega) (by omega))
  obtain ⟨V,hV,_,hv,G⟩ := collapse r' w' (fun a => hn _) (fun a => hr _) (fun a => hc _) m hq
    (fun a b ha hb he => Nat.add_left_cancel (hi (n+a) (n+b) (by omega) (by omega) he))
  have distinct (a b : ℕ) (ha : a ≤ n+m) (hb : b ≤ n+m) (he : a ≠ b) : r a ≠ r b :=
    fun e => he (hi a b ha hb e)
  let D (t : Fin k → T) := d (t (r (n+m)), t (r 0))
  let F (t : Fin k → T) := D t * path r' w' m t
  have hF (a) (ha : 0 < a) (hb : a < n) (t : Fin k → T) (x) :
      F (Function.update t (r a) x) = F t := by
    have h1 := distinct (n+m) a le_rfl (by omega) (by omega)
    have h2 := distinct 0 a (by omega) (by omega) (by omega)
    unfold F D
    rw [Function.update_of_ne h1,Function.update_of_ne h2]
    congr 1
    apply prod_congr rfl
    intro l hl'
    have := mem_range.mp hl'
    have e1 := distinct (n+l) a (by omega) (by omega) (by omega)
    have e2 := distinct (n+(l+1)) a (by omega) (by omega) (by omega)
    simp only [r',Function.update_of_ne e1,Function.update_of_ne e2]
  let M (t : Fin k → T) := U (t (r 0), t (r n)) * D t
  have hM (a) (ha : 0 < a) (hb : a < m) (t : Fin k → T) (x) :
      M (Function.update t (r' a) x) = M t := by
    have h1 := distinct (n+m) (n+a) le_rfl (by omega) (by omega)
    have h2 := distinct 0 (n+a) (by omega) (by omega) (by omega)
    have h3 := distinct n (n+a) (by omega) (by omega) (by omega)
    simp only [M,D,r',Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
  have eq : (fun t => D t * path r w (n+m) t) = (fun t => path r w n t * F t) := by
    funext t
    simp only [F,path,prod_range_add,r',w',← Nat.add_assoc]
    ac_rfl
  have eq' : (fun t => U (t (r 0), t (r n)) * F t) =
      (fun t => path r' w' m t * M t) := by
    funext t
    unfold F M
    ac_rfl
  change |avg (fun t => D t * path r w (n+m) t)| ≤ _
  rw [eq,H _ hF,eq',G _ hM]
  have h1 := distinct 0 (n+m) (by omega) le_rfl (by omega)
  have h2 := distinct n (n+m) (by omega) le_rfl (by omega)
  have h3 := distinct n 0 (by omega) (by omega) (by omega)
  apply swap_bound h1
  intro s
  let u (x : T) := V (s (r n), x)
  let v (y : T) := U (y, s (r n))
  have bu (x) : 0 ≤ u x ∧ u x ≤ 2^(m-1) := ⟨hV _,hv ht _⟩
  have bv (y) : 0 ≤ v y ∧ v y ≤ 2^(n-1) := ⟨hU _,hu hl _⟩
  rw [show n+m-2 = m-1+(n-1) by omega,pow_add]
  refine le_trans (le_of_eq (congrArg abs ?_)) (hd.product u v (by positivity) (by positivity) bu bv)
  apply sum_congr rfl
  rintro ⟨x,y⟩ _
  simp only [replacePair,r',Nat.add_zero,M,D,u,v,ite_eq_right h1,ite_eq_right h2,
    ite_eq_right h3,↓reduceIte]


/-- List the remaining arcs in order after deleting position i. -/
private lemma order (hk : 3 ≤ k) (i : Fin k) :
    ∃ r : ℕ → Fin k, r 0 = finRotate k i ∧ r (k-1) = i ∧
      (∀ a, r (a+1) = finRotate k (r a)) ∧
      (∀ a b, a ≤ k-1 → b ≤ k-1 → r a = r b → a = b) ∧
      (range (k-1)).image r = univ.erase i := by
  cases k with
  | zero => omega
  | succ n =>
    let r (a : ℕ) := (finRotate (n+1))^[a] (finRotate (n+1) i)
    have eq (a : ℕ) (ha : a ≤ n) :
        r a = finRotate (n+1) i + (⟨a,by omega⟩ : Fin (n+1)) := by
      exact (congrArg (fun f : Fin (n+1) → Fin (n+1) => f (finRotate (n+1) i))
        (finCycle_eq_finRotate_iterate (k := (⟨a,by omega⟩ : Fin (n+1))))).symm
    have hi (a b) (ha : a ≤ n) (hb : b ≤ n) (e : r a = r b) : a = b := by
      rw [eq a ha, eq b hb] at e
      exact congrArg Fin.val (add_left_cancel e)
    have last : r n = i := by
      rw [eq n le_rfl]
      change finRotate (n+1) i + Fin.last n = i
      rw [finRotate_apply,add_assoc,add_comm (1 : Fin (n+1)),Fin.last_add_one,add_zero]
    rw [Nat.add_sub_cancel]
    refine ⟨r,rfl,last,fun a => Function.iterate_succ_apply' _ _ _,hi,?_⟩
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      have h := mem_range.mp ha
      exact mem_erase.mpr ⟨fun he => h.ne (hi a n h.le le_rfl (he.trans last.symm)),mem_univ _⟩
    rw [card_image_of_injOn (show Set.InjOn r (↑(range n)) from
      fun _ ha _ hb => hi _ _ (mem_range.mp ha).le (mem_range.mp hb).le),
      card_range,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega

private lemma cut_path (hk : 3 ≤ k) {η : ℝ} (i : Fin k)
    (d : T × T → ℝ) (hd : Cut.Bound d η)
    (w : Fin k → T × T → ℝ) (hn : ∀ a z, 0 ≤ w a z)
    (hr : ∀ a, Row (w a) 2) (hc : ∀ a, Col (w a))
    (A B : Fin k) (hab : A ≠ B) (ha : A ≠ i) (hb : B ≠ i)
    (hA : ∀ z, w A z ≤ 1) (hB : ∀ z, w B z ≤ 1) :
    |avg (fun s : Fin k → T => d (edge s i) * ∏ l ∈ univ.erase i, w l (edge s l))| ≤
      2^(k-3) * η := by
  obtain ⟨r,h0,hl,hs,hi,he⟩ := order hk i
  have hAA : A ∈ (range (k-1)).image r := he.symm ▸ mem_erase.mpr ⟨ha,mem_univ _⟩
  have hBB : B ∈ (range (k-1)).image r := he.symm ▸ mem_erase.mpr ⟨hb,mem_univ _⟩
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hAA
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hBB
  have hlt := mem_range.mp ha'
  have hlt' := mem_range.mp hb'
  let W (l : ℕ) := w (r l)
  have split : ∃ j l, j < l ∧ l < k-1 ∧ (∀ z, W j z ≤ 1) ∧ (∀ z, W l z ≤ 1) := by
    rcases lt_or_gt_of_ne (show a ≠ b from fun e => hab (congrArg r e)) with h | h
    · exact ⟨a,b,h,hlt',hA,hB⟩
    exact ⟨b,a,h,hlt,hB,hA⟩
  obtain ⟨j,l,hjl,hk',hj,hl'⟩ := split
  let n := j+1
  let m := k-1-n
  have heq : n+m = k-1 := by unfold n m; omega
  have hsplit := split_bound r W (fun a => hn _) (fun a => hr _) (fun a => hc _) n m
    (by unfold n; omega) (by unfold m n; omega)
    (fun x y hx hy => hi x y (by omega) (by omega))
    ⟨j,by unfold n; omega,hj⟩
    ⟨l-n,by unfold m n; omega, by rw [Nat.add_sub_of_le (show n ≤ l by unfold n; omega)]; exact hl'⟩
    d hd
  rw [heq,show k-1-2 = k-3 by omega] at hsplit
  refine le_trans (le_of_eq (congrArg abs (congrArg avg ?_))) hsplit
  funext s
  rw [hl,h0,← he,prod_image (show Set.InjOn r (↑(range (k-1))) from
    fun _ hx _ hy => hi _ _ (mem_range.mp hx).le (mem_range.mp hy).le)]
  simp only [path,W,hs,edge]


private lemma difference (hk : 3 ≤ k) {η : ℝ} (hη : 0 < η)
    (v f g : Fin k → T × T → ℝ) (good : Regime.sparse.good v)
    (hf : ∀ i z, 0 ≤ f i z ∧ f i z ≤ v i z)
    (hg : ∀ i, Cut.Unit (g i))
    (cut : ∀ i, Cut.Bound (fun z => f i z - g i z) η)
    (keep : ∀ i, (∀ z, v i z = 1) → g i = f i)
    (w : Fin k → T × T → ℝ) (hw : ∀ l, w l = f l ∨ w l = g l)
    (i : Fin k) :
    |avg (fun s : Fin k → T => (f i (edge s i) - g i (edge s i)) *
      ∏ l ∈ univ.erase i, w l (edge s l))| ≤ 2^(k-3) * η := by
  by_cases he : g i = f i
  · simp only [he,sub_self,zero_mul,avg_const,abs_zero]
    positivity
  unfold Regime.good at good
  obtain ⟨hu,hv,A,B,hab,hA,hB⟩ := good
  have ha : A ≠ i := by rintro rfl; exact he (keep _ hA)
  have hb : B ≠ i := by rintro rfl; exact he (keep _ hB)
  have small (u : T → ℝ) (h : ∀ x, u x ≤ 1) :
      ∑ x, u x ≤ 2 * Fintype.card T := by
    refine le_trans (sum_le_sum (s := univ) (fun x _ => h x)) ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  refine cut_path hk i _ (cut i) w ?_ ?_ ?_ A B hab ha hb ?_ ?_
  · intro l z
    rcases hw l with h | h
    · rw [h]; exact (hf l z).1
    rw [h]; exact (hg l z).1
  · intro l x
    rcases hw l with h | h
    · rw [h]; exact (sum_le_sum (fun y _ => (hf l (x,y)).2)).trans (hu l x)
    rw [h]; exact small _ (fun y => (hg l (x,y)).2)
  · intro l y
    rcases hw l with h | h
    · rw [h]; exact (sum_le_sum (fun x _ => (hf l (x,y)).2)).trans (hv l y)
    rw [h]; exact small _ (fun x => (hg l (x,y)).2)
  · intro z
    rcases hw A with h | h
    · rw [h]; exact (hf A z).2.trans_eq (hA z)
    rw [h]; exact (hg A z).2
  intro z
  rcases hw B with h | h
  · rw [h]; exact (hf B z).2.trans_eq (hB z)
  rw [h]; exact (hg B z).2

end Paths

/-- Sparse counting with two unrestricted edges. -/
theorem counting_sparse {k : ℕ} (hk : 3 ≤ k) : Counting k .sparse := by
  intro T _ _ η hη v f g good hf hg cut keep
  let w (S : Finset (Fin k)) (i : Fin k) := if i ∈ S then f i else g i
  let W (S : Finset (Fin k)) (s : Fin k → T) := ∏ i, w S i (edge s i)
  have hw (S : Finset (Fin k)) (i : Fin k) : w S i = f i ∨ w S i = g i := by
    unfold w
    split <;> simp
  have H (S : Finset (Fin k)) :
      |avg (W S) - avg (W ∅)| ≤ S.card * (2^(k-3) * η) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have h := Paths.difference hk hη v f g good hf hg cut keep (w S) (hw S) i

      have he : (fun t => W (insert i S) t - W S t) = fun t =>
          (f i (edge t i) - g i (edge t i)) *
            ∏ l ∈ univ.erase i, w S l (edge t l) := by
        funext t
        have eq : (∏ l ∈ univ.erase i, w (insert i S) l (edge t l)) =
            ∏ l ∈ univ.erase i, w S l (edge t l) := by
          apply prod_congr rfl
          intro l hl
          simp [w,(mem_erase.mp hl).1]
        unfold W
        rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun l => w S l (edge t l))
          (mem_univ i),eq,← sub_mul]
        simp [w,hi]
      refine (abs_sub_le _ (avg (W S)) _).trans ?_
      rw [← avg_sub,he,card_insert_of_notMem hi,Nat.cast_succ,add_mul,one_mul,add_comm
        ((S.card : ℝ) * _)]
      exact add_le_add h ih
  simpa [W,w,Regime.factor,mul_assoc] using H univ

end
end YK3.Transfer
