module

public import Mathlib.Tactic.Ring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity.Basic

@[expose] public section

namespace Recht
noncomputable section
set_option maxHeartbeats 6000000

def B (t : ℝ) := (1-t)*(1-2*t)^2
def beta (t : ℝ) := 1-4*t+3*t^2
def L (t : ℝ) := 1-4*t-2/5
def C (t : ℝ) := 1+2/5+2/5*(1-2*t)-1/25
def P (t s : ℝ) :=
  (1-2*t)*s^3-(2*t-3*t^2)*s^2+t^2*(1-t)*s+
  t*s^2*(1-3*t^2-2*(1-2*t)*s)+(1-2*t)^2/beta t*(1-s)^2*(s-t*s^2)
def N (t s : ℝ) :=
  L t*s^3-(2/5*(1-2*t)-1/25)*s^2+1/25*(1-t)*s+
  s*(C t-2*L t*s)^2/(16*(t+1/5))

lemma beta_pos {t : ℝ} (h : t ≤ 1/5) : 0 < beta t := by
  unfold beta
  nlinarith [sq_nonneg t]

-- Homogeneous Bernstein expansions include the endpoints.
def qP (t s : ℝ) := -4*s^3*t^3 + 4*s^3*t^2 - s^3*t + 12*s^2*t^4 - 24*s^2*t^3 + 23*s^2*t^2 - 11*s^2*t + 2*s^2 - 9*s*t^5 + 33*s*t^4 - 46*s*t^3 + 26*s*t^2 - 5*s*t - 12*t^5 + 40*t^4 - 51*t^3 + 31*t^2 - 9*t + 1

lemma qP_pos {t s : ℝ} (ht : 0 ≤ t) (hn : t ≤ 1/6 ∨ t = 1/5)
    (hs : 0 ≤ s) (hu : s ≤ 1) : 0 < qP t s := by
  rcases hn with h | rfl
  · have a : 0 ≤ 1-6*t := by linarith
    rw [show qP t s = 1/1000 + (
      156551*s^3*(6*t)^5 +
      1156630*s^3*(6*t)^4*(1-6*t) +
      3373260*s^3*(6*t)^3*(1-6*t)^2 +
      4856760*s^3*(6*t)^2*(1-6*t)^3 +
      3454380*s^3*(6*t)*(1-6*t)^4 +
      971676*s^3*(1-6*t)^5 +
      182778*s^2*(1-s)*(6*t)^5 +
      1505640*s^2*(1-s)*(6*t)^4*(1-6*t) +
      4770780*s^2*(1-s)*(6*t)^3*(1-6*t)^2 +
      7334280*s^2*(1-s)*(6*t)^2*(1-6*t)^3 +
      5503140*s^2*(1-s)*(6*t)*(1-6*t)^4 +
      1619028*s^2*(1-s)*(1-6*t)^5 +
      51903*s*(1-s)^2*(6*t)^5 +
      597390*s*(1-s)^2*(6*t)^4*(1-6*t) +
      2256780*s*(1-s)^2*(6*t)^3*(1-6*t)^2 +
      3869280*s*(1-s)^2*(6*t)^2*(1-6*t)^3 +
      3127140*s*(1-s)^2*(6*t)*(1-6*t)^4 +
      971028*s*(1-s)^2*(1-6*t)^5 +
      49676*(1-s)^3*(6*t)^5 +
      368380*(1-s)^3*(6*t)^4*(1-6*t) +
      1081260*(1-s)^3*(6*t)^3*(1-6*t)^2 +
      1571760*(1-s)^3*(6*t)^2*(1-6*t)^3 +
      1132380*(1-s)^3*(6*t)*(1-6*t)^4 +
      323676*(1-s)^3*(1-6*t)^5)/324000 by unfold qP; ring]
    have d : 0 ≤ 1-s := by linarith
    positivity
  · rcases le_total s (1/2) with h | h
    · have a : 0 ≤ 1-2*s := by linarith
      rw [show qP (1/5) s = 1/1000 + (
        1998*(2*s)^3 +
        3305*(2*s)^2*(1-2*s) +
        3361*(2*s)*(1-2*s)^2 +
        2279*(1-2*s)^3)/25000 by unfold qP; ring]
      positivity
    · have a : 0 ≤ 2*s-1 := by linarith
      have d : 0 ≤ 1-s := by linarith
      rw [show qP (1/5) s = 1/1000 + (
        7207*(2*s-1)^3 +
        14117*(2*s-1)^2*(2*(1-s)) +
        8683*(2*s-1)*(2*(1-s))^2 +
        1998*(2*(1-s))^3)/25000 by unfold qP; ring]
      positivity
def qN (t s : ℝ) := 112*s^3*t/5 - 84*s^3/25 - 672*s^2*t/25 + 672*s^2/125 + 288*s*t/125 - 2016*s/625 - 64*t^4 + 576*t^3/5 - 272*t^2/5 + 16/5

lemma qN_pos {t s : ℝ} (ht : 0 ≤ t) (hn : t ≤ 1/6 ∨ t = 1/5)
    (hs : 0 ≤ s) (hu : s ≤ 1) : 0 < qN t s := by
  rcases hn with h | rfl
  · have a : 0 ≤ 1-6*t := by linarith
    rw [show qN t s = 1/1000 + (
      242827*s^3*(6*t)^4 +
      1774188*s^3*(6*t)^3*(1-6*t) +
      3781602*s^3*(6*t)^2*(1-6*t)^2 +
      3075948*s^3*(6*t)*(1-6*t)^3 +
      805707*s^3*(1-6*t)^4 +
      699969*s^2*(1-s)*(6*t)^4 +
      6271236*s^2*(1-s)*(6*t)^3*(1-6*t) +
      14361894*s^2*(1-s)*(6*t)^2*(1-6*t)^2 +
      12301956*s^2*(1-s)*(6*t)*(1-6*t)^3 +
      3451329*s^2*(1-s)*(1-6*t)^4 +
      1487937*s*(1-s)^2*(6*t)^4 +
      7764228*s*(1-s)^2*(6*t)^3*(1-6*t) +
      14113062*s*(1-s)^2*(6*t)^2*(1-6*t)^2 +
      10477188*s*(1-s)^2*(6*t)*(1-6*t)^3 +
      2580417*s*(1-s)^2*(1-6*t)^4 +
      879595*(1-s)^3*(6*t)^4 +
      4174380*(1-s)^3*(6*t)^3*(1-6*t) +
      7161570*(1-s)^3*(6*t)^2*(1-6*t)^2 +
      5182380*(1-s)^3*(6*t)*(1-6*t)^3 +
      1295595*(1-s)^3*(1-6*t)^4)/405000 by unfold qN; ring]
    have d : 0 ≤ 1-s := by linarith
    positivity
  · rcases le_total s (1/2) with h | h
    · have a : 0 ≤ 1-2*s := by linarith
      rw [show qN (1/5) s = 1/1000 + (
        2999*(2*s)^3 +
        13809*(2*s)^2*(1-2*s) +
        20721*(2*s)*(1-2*s)^2 +
        9211*(1-2*s)^3)/5000 by unfold qN; ring]
      positivity
    · have a : 0 ≤ 2*s-1 := by linarith
      have d : 0 ≤ 1-s := by linarith
      rw [show qN (1/5) s = 1/1000 + (
        987*(2*s-1)^3 +
        1473*(2*s-1)^2*(2*(1-s)) +
        4185*(2*s-1)*(2*(1-s))^2 +
        2999*(2*(1-s))^3)/5000 by unfold qN; ring]
      positivity

lemma P_gap {t s : ℝ} (ht : t ≤ 1/5) :
    B t - P t s = (1-s)*(qP t s / beta t) := by
  have h := (beta_pos ht).ne'
  unfold B P qP
  field_simp
  unfold beta
  ring

lemma N_gap {t s : ℝ} (ht : 0 ≤ t) :
    B t - N t s = qN t s / (16*(t+1/5)) := by
  unfold B N qN L C
  field_simp
  ring
