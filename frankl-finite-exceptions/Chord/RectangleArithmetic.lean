module

public import Chord.HomogeneousRectangle

@[expose] public section

/-! Exact rational coefficient arithmetic for certificate rectangles.
The operations evaluate by the same Horner rule as the packed rows. -/

namespace Chord.Packing

def addLists {A : Type*} [Add A] : List A → List A → List A
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: addLists as bs

def addRationalRows : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => addLists a b :: addRationalRows as bs

def evalRat (x : ℝ) (a : List ℚ) : ℝ :=
  evalReal x (a.map fun q : ℚ => (q : ℝ))

def evalRows (x y : ℝ) (a : List (List ℚ)) : ℝ :=
  evalReal y (a.map (evalRat x))

private theorem evalRat_addLists (x : ℝ) (a b : List ℚ) :
    evalRat x (addLists a b) = evalRat x a+evalRat x b := by
  induction a generalizing b with
  | nil => simp [addLists,evalRat,evalReal]
  | cons a as ih =>
    cases b with
    | nil => simp [addLists,evalRat,evalReal]
    | cons b bs =>
      change (↑(a+b) : ℝ)+x*evalRat x (addLists as bs) =
        ((a : ℝ)+x*evalRat x as)+((b : ℝ)+x*evalRat x bs)
      rw [Rat.cast_add,ih]
      ring

private theorem evalRows_addRationalRows (x y : ℝ) (a b : List (List ℚ)) :
    evalRows x y (addRationalRows a b) = evalRows x y a+evalRows x y b := by
  induction a generalizing b with
  | nil => simp [addRationalRows,evalRows,evalReal]
  | cons a as ih =>
    cases b with
    | nil => simp [addRationalRows,evalRows,evalReal]
    | cons b bs =>
      change evalRat x (addLists a b)+y*evalRows x y (addRationalRows as bs) =
        (evalRat x a+y*evalRows x y as)+(evalRat x b+y*evalRows x y bs)
      rw [evalRat_addLists,ih]
      ring

def scale (c : ℚ) (a : List ℚ) : List ℚ :=
  a.map (c * ·)

private theorem evalRat_scale (x : ℝ) (c : ℚ) (a : List ℚ) :
    evalRat x (scale c a) = (c : ℝ)*evalRat x a := by
  induction a with
  | nil => simp [scale,evalRat,evalReal]
  | cons a as ih =>
    change (↑(c*a) : ℝ)+x*evalRat x (scale c as) = c*((a : ℝ)+x*evalRat x as)
    rw [Rat.cast_mul,ih]
    ring

def mulLists : List ℚ → List ℚ → List ℚ
  | [], _ => []
  | a :: as, b => addLists (scale a b) (0 :: mulLists as b)

private theorem evalRat_mulLists (x : ℝ) (a b : List ℚ) :
    evalRat x (mulLists a b) = evalRat x a*evalRat x b := by
  induction a with
  | nil => simp [mulLists,evalRat,evalReal]
  | cons a as ih =>
    rw [mulLists,evalRat_addLists,evalRat_scale]
    change (a : ℝ)*evalRat x b+(((0 : ℚ) : ℝ)+x*evalRat x (mulLists as b)) =
      ((a : ℝ)+x*evalRat x as)*evalRat x b
    rw [Rat.cast_zero,zero_add,ih]
    ring

def mulRationalRows : List (List ℚ) → List (List ℚ) → List (List ℚ)
  | [], _ => []
  | a :: as, b =>
    addRationalRows (b.map (mulLists a)) ([] :: mulRationalRows as b)

private theorem evalRows_mulRationalRows (x y : ℝ) (a b : List (List ℚ)) :
    evalRows x y (mulRationalRows a b) = evalRows x y a * evalRows x y b := by
  have hz (c : List ℚ) (r : List (List ℚ)) :
      evalRows x y (r.map (mulLists c)) = evalRat x c * evalRows x y r := by
    induction r with
    | nil => simp [evalRows, evalReal]
    | cons cell row ih =>
      change evalRat x (mulLists c cell) + y * evalRows x y (row.map (mulLists c)) =
        evalRat x c * (evalRat x cell + y * evalRows x y row)
      rw [evalRat_mulLists, ih]
      ring
  induction a with
  | nil => simp [mulRationalRows, evalRows, evalReal]
  | cons head tail ih =>
    rw [mulRationalRows, evalRows_addRationalRows, hz]
    change evalRat x head * evalRows x y b +
      (0 + y * evalRows x y (mulRationalRows tail b)) =
      (evalRat x head + y * evalRows x y tail)*evalRows x y b
    rw [ih]
    ring

def rowTerms (j i : ℕ) : List ℚ → List RectangleTerm
  | [] => []
  | a :: tail => ⟨a, i, j⟩ :: rowTerms j (i+1) tail

private theorem evaluateTerms_rowTerms (x y : ℝ) (j i : ℕ) (r : List ℚ) :
    evaluateTerms (rowTerms j i r) x y = x^i*y^j*evalRat x r := by
  induction r generalizing i with
  | nil => simp [rowTerms, evaluateTerms, evalRat, evalReal]
  | cons head tail ih =>
    change (head : ℝ)*x^i*y^j+evaluateTerms (rowTerms j (i+1) tail) x y =
      x^i*y^j*((head : ℝ)+x*evalRat x tail)
    rw [ih, pow_succ]
    ring

def gridTermsFrom (j : ℕ) : List (List ℚ) → List RectangleTerm
  | [] => []
  | r :: rows => rowTerms j 0 r ++ gridTermsFrom (j+1) rows

def gridTerms (rows : List (List ℚ)) : List RectangleTerm := gridTermsFrom 0 rows

private theorem evaluateTerms_gridTermsFrom (x y : ℝ) (j : ℕ) (r : List (List ℚ)) :
    evaluateTerms (gridTermsFrom j r) x y = y^j * evalRows x y r := by
  induction r generalizing j with
  | nil => simp [gridTermsFrom, evaluateTerms, evalRows, evalReal]
  | cons head tail ih =>
    rw [gridTermsFrom]
    unfold evaluateTerms
    rw [List.map_append, List.sum_append]
    change evaluateTerms (rowTerms j 0 head) x y + evaluateTerms (gridTermsFrom (j+1) tail) x y =
      y^j*(evalRat x head+y*evalRows x y tail)
    rw [evaluateTerms_rowTerms, ih, pow_zero, one_mul, pow_succ]
    ring

private theorem evaluateTerms_gridTerms (x y : ℝ) (r : List (List ℚ)) :
    evaluateTerms (gridTerms r) x y = evalRows x y r := by
  rw [gridTerms, evaluateTerms_gridTermsFrom, pow_zero, one_mul]

theorem evaluateTerms_grid_add (x y : ℝ) (a b : List (List ℚ)) :
    evaluateTerms (gridTerms (addRationalRows a b)) x y =
      evaluateTerms (gridTerms a) x y + evaluateTerms (gridTerms b) x y := by
  simp only [evaluateTerms_gridTerms, evalRows_addRationalRows]

theorem evaluateTerms_grid_mul (x y : ℝ) (a b : List (List ℚ)) :
    evaluateTerms (gridTerms (mulRationalRows a b)) x y =
      evaluateTerms (gridTerms a) x y * evaluateTerms (gridTerms b) x y := by
  simp only [evaluateTerms_gridTerms, evalRows_mulRationalRows]

def rationalPolynomialValue (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a :: row => (a : ℝ)+x*rationalPolynomialValue x row

private theorem rationalPolynomialValue_eq_evalRat (x : ℝ) (a : List ℚ) :
    rationalPolynomialValue x a = evalRat x a := by
  induction a with
  | nil => rfl
  | cons head tail ih =>
    change (head : ℝ)+x*rationalPolynomialValue x tail =
      (head : ℝ)+x*evalRat x tail
    rw [ih]

@[simp] theorem evaluateTerms_grid_nil (x y : ℝ) :
    evaluateTerms (gridTerms []) x y = 0 := rfl

theorem evaluateTerms_grid_cons (x y : ℝ) (a : List ℚ) (r : List (List ℚ)) :
    evaluateTerms (gridTerms (a :: r)) x y =
      rationalPolynomialValue x a + y*evaluateTerms (gridTerms r) x y := by
  simp only [evaluateTerms_gridTerms, rationalPolynomialValue_eq_evalRat]
  rfl

def nonzeroTerms (terms : List RectangleTerm) : List RectangleTerm :=
  terms.filter fun t => t.coefficient ≠ 0

theorem evaluateTerms_nonzeroTerms (x y : ℝ) (terms : List RectangleTerm) :
    evaluateTerms (nonzeroTerms terms) x y = evaluateTerms terms x y := by
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    by_cases ht : t.coefficient = 0
    · simp only [nonzeroTerms, List.filter_cons, ht, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, ite_false] at ih ⊢
      simpa [evaluateTerms, ht] using ih
    · simp only [nonzeroTerms, List.filter_cons, ht, ne_eq, not_false_eq_true,
        decide_true, ite_true] at ih ⊢
      simp only [evaluateTerms, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]

def scaleGridAxis (b c : ℚ) : List ℚ → List ℚ
  | [] => []
  | q :: r => c*q :: scaleGridAxis b (c*b) r

def scaleGridCoordinates (u v c : ℚ) : List (List ℚ) → List (List ℚ)
  | [] => []
  | r :: rows => scaleGridAxis u c r :: scaleGridCoordinates u v (c*v) rows

private theorem evalRat_scaleGridAxis (x : ℝ) (b c : ℚ) (row : List ℚ) :
    evalRat x (scaleGridAxis b c row) = (c : ℝ)*evalRat ((b : ℝ)*x) row := by
  induction row generalizing c with
  | nil => simp [scaleGridAxis,evalRat,evalReal]
  | cons head tail ih =>
    change (↑(c*head) : ℝ)+x*evalRat x (scaleGridAxis b (c*b) tail) =
      (c : ℝ)*((head : ℝ)+(b : ℝ)*x*evalRat ((b : ℝ)*x) tail)
    rw [ih, Rat.cast_mul, Rat.cast_mul]
    ring

private theorem evalRows_scaleGridCoordinates (x y : ℝ) (u v c : ℚ) (rows : List (List ℚ)) :
    evalRows x y (scaleGridCoordinates u v c rows) = (c : ℝ)*evalRows ((u : ℝ)*x) ((v : ℝ)*y) rows := by
  induction rows generalizing c with
  | nil => simp [scaleGridCoordinates,evalRows,evalReal]
  | cons head tail ih =>
    change evalRat x (scaleGridAxis u c head) + y*evalRows x y (scaleGridCoordinates u v (c*v) tail) =
      (c : ℝ)*(evalRat ((u : ℝ)*x) head+((v : ℝ)*y)*evalRows ((u : ℝ)*x) ((v : ℝ)*y) tail)
    rw [evalRat_scaleGridAxis,ih,Rat.cast_mul]
    ring

theorem polyReal_eq_scaledGrid (x y : ℝ) (u v c : ℚ) (grid : List (List ℚ))
    (raw : List (List ℤ))
    (hraw : raw.map (fun row => row.map (Int.cast : ℤ → ℚ)) = scaleGridCoordinates u v c grid) :
    polyReal x y raw = (c : ℝ)*evaluateTerms (gridTerms grid) ((u : ℝ)*x) ((v : ℝ)*y) := by
  have h : polyReal x y raw =
      evalRows x y (raw.map (fun row => row.map (Int.cast : ℤ → ℚ))) := by
    unfold polyReal evalRows evalRat
    simp [List.map_map,Function.comp_def]
  rw [h,hraw,evalRows_scaleGridCoordinates,evaluateTerms_gridTerms]

end Chord.Packing
