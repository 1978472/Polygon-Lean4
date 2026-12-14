import Polygon.Forms
namespace Polygon
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem square_cost (d v x k : ℝ) (hd : 0 < d) :
    2*k*v*x ≤ d*x^2+k^2*(v^2/d) := by
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hd]
  nlinarith only [sq_nonneg (d*x-k*v)]

theorem fixed_parameter {P b S : ℝ} (hp : 0 < P) (hb : b = P/(1+P^2))
    (hs : H P < S) :
    b+2*(b/P)^2*P-(1+2*(b/P))^2*S < 0 := by
  subst b
  have eq : P/(1+P^2)+2*(P/(1+P^2)/P)^2*P =
      (1+2*(P/(1+P^2)/P))^2 * H P := by
    unfold H
    field_simp
    ring
  rw [eq, ← mul_sub]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hs)

theorem exterior {p P : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4) {t w u : ι → ℝ}
    (hw : ∀ i, 0 < w i) (ht : ∀ i, w i < t i)
    (hu : ∃ i, u i ≠ 0) (hp : 0 < P)
    (hd : 0 < P - ∑ i, t i) (hw' : 0 < (∑ i, w i) - P/(1+P^2))
    (hs : H P < ∑ i, t i*w i/(t i+2*w i)) :
    Q p (quad t u + lin t u ^ 2 / (P - ∑ i, t i))
      (quad w u - lin w u ^ 2 / ((∑ i, w i) - P/(1+P^2))) < 0 := by
  let b := P/(1+P^2)
  let a := b/P
  let D := P - ∑ i, t i
  let W := (∑ i, w i) - b
  let d := fun i => t i+2*w i
  let B := (∑ i, (w i-a*t i)^2/d i) + a^2*D
  let E := quad d u + lin t u ^ 2 / D
  have hD : 0 < D := hd
  have hW : 0 < W := hw'
  have hdi (i : ι) : 0 < d i := by unfold d; linarith [hw i,ht i]
  have q := quad_strict ht hu
  have nn : 0 ≤ quad w u := Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have en : quad d u = quad t u + 2*quad w u := by
    unfold quad d
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have nt : 0 ≤ lin t u ^ 2 / D := by positivity
  have nw : 0 ≤ lin w u ^ 2 / W := by positivity
  have pe : 0 < E := by unfold E; linarith
  apply interpolate lo hi
  · change -(quad t u + lin t u ^ 2 / D) - (1-2)*(quad w u - lin w u ^ 2 / W) < 0
    linarith
  have eq : (∑ i, 2*((w i-a*t i)^2/d i)) =
      ∑ i, (w i + 2*a^2*t i - (1+2*a)^2*(t i*w i/d i)) := by
    apply Finset.sum_congr rfl
    intro i _
    have hn := hdi i
    field_simp
    unfold d
    ring
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at eq
  have small : 2*B < W := by
    have f := fixed_parameter (b := b) hp rfl hs
    change b+2*a^2*P-(1+2*a)^2*(∑ i, t i*w i/d i) < 0 at f
    unfold B W D
    linarith only [eq,f]
  have young (k : ℝ) : 2*k*lin w u ≤ E+k^2*B := by
    have ineq := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      square_cost (d i) (w i-a*t i) (u i) k (hdi i)
    have lhs : (∑ i, 2*k*(w i-a*t i)*u i) = 2*k*lin w u - 2*k*a*lin t u := by
      unfold lin
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [lhs, Finset.sum_add_distrib, ← Finset.mul_sum] at ineq
    have aux : 2*k*a*lin t u ≤ lin t u ^ 2 / D + k^2*a^2*D := by
      rw [← sub_le_iff_le_add, le_div_iff₀ hD]
      nlinarith only [sq_nonneg (lin t u - k*a*D)]
    unfold E B quad
    linarith only [aux,ineq]
  have key : 2*(lin w u ^ 2/W) < E := by
    by_cases hv : lin w u = 0
    · simpa [hv] using pe
    let k := 2*lin w u/W
    have kn : k ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hv) hW.ne'
    have e : 2*k*lin w u - k^2*(W/2) = 2*(lin w u ^ 2/W) := by
      unfold k
      field_simp
      ring
    rw [← e]
    linarith only [young k,mul_lt_mul_of_pos_left small (sq_pos_of_ne_zero kn)]
  unfold E at key
  change -(quad t u + lin t u ^ 2 / D) - (4-2)*(quad w u - lin w u ^ 2 / W) < 0
  linarith only [key,en]
end
end Polygon
