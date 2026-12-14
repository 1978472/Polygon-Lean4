import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Polygon
noncomputable section
def H (t : ℝ) := t/(3+t^2)

theorem tangent_gap (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a*b < 1) :
    H ((a+b)/(1-a*b)) < H a + H b := by
  have h := sub_pos.mpr hab
  have e : H a + H b - H ((a+b)/(1-a*b)) =
      4*a*b*(a+b)*(a^2*b^2+a^2+a*b+b^2) /
      ((a^2+3)*(b^2+3)*((a+b)^2+3*(1-a*b)^2)) := by
    unfold H
    field_simp
    ring
  apply sub_pos.mp
  rw [e]
  positivity

def Q (p A B : ℝ) := -A-(p-2)*B
theorem interpolate {p A B : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4)
    (one : Q 1 A B < 0) (four : Q 4 A B < 0) : Q p A B < 0 := by
  unfold Q at *
  rcases eq_or_lt_of_le lo with e|e
  · rwa [← e]
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hi) one.le,
    mul_neg_of_pos_of_neg (sub_pos.mpr e) four]

variable {ι : Type*} [Fintype ι]
def lin (t u : ι → ℝ) := ∑ i, t i*u i
def quad (t u : ι → ℝ) := ∑ i, t i*u i^2
def variance (t u : ι → ℝ) := quad t u - lin t u ^ 2 / (∑ i, t i)

theorem quad_strict {t w u : ι → ℝ} (ht : ∀ i, w i < t i) (hu : ∃ i, u i ≠ 0) :
    quad w u < quad t u := by
  obtain ⟨i,h⟩ := hu
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_right (ht j).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_right (ht i) (sq_pos_of_ne_zero h)⟩

theorem center (t u : ι → ℝ) (c : ℝ) :
    quad t (fun i => u i - c) = quad t u - 2*c*lin t u + c^2 * ∑ i, t i := by
  unfold quad lin
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem min_var (t u : ι → ℝ) (ht : 0 < ∑ i, t i) (c : ℝ) :
    variance t u ≤ quad t (fun i => u i - c) := by
  rw [center, variance, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ ht]
  nlinarith only [sq_nonneg (lin t u - c * ∑ i, t i)]

theorem var_nonneg {w : ι → ℝ} (hw : ∀ i, 0 < w i) (u : ι → ℝ) :
    0 ≤ variance w u := by
  by_cases h : Nonempty ι
  · have ht : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
    have e : variance w u = quad w (fun i => u i - lin w u / ∑ j, w j) := by
      rw [center, variance]
      field_simp
      ring
    rw [e]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  · haveI := not_nonempty_iff.mp h
    simp [variance,quad,lin]

theorem acute {p : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4) {t w u : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < t i) (hu : ∀ c : ℝ, ∃ i, u i ≠ c) :
    Q p (variance t u) (variance w u) < 0 := by
  haveI : Nonempty ι := ⟨(hu 0).choose⟩
  have sw : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have st : 0 < ∑ i, t i :=
    Finset.sum_pos (fun i _ => (hw i).trans (ht i)) Finset.univ_nonempty
  let c := lin t u / ∑ i, t i
  have e : variance t u = quad t (fun i => u i - c) := by
    rw [center,variance]
    unfold c
    field_simp
    ring
  obtain ⟨i,h⟩ := hu c
  have key := (min_var w u sw c).trans_lt (quad_strict ht ⟨i,sub_ne_zero.mpr h⟩)
  rw [← e] at key
  apply interpolate lo hi <;> unfold Q <;> linarith [var_nonneg hw u]

theorem diameter {p : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4) {t w u : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < t i) (hu : ∃ i, u i ≠ 0) :
    Q p (quad t u) (variance w u) < 0 := by
  have h : variance w u ≤ quad w u := sub_le_self _ (div_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ => (hw i).le))
  apply interpolate lo hi <;> unfold Q <;> linarith [quad_strict ht hu,var_nonneg hw u]
end
end Polygon
