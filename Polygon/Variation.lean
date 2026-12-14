import Polygon.Weights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

namespace Polygon
noncomputable section
open Real Filter Topology
variable {ι : Type*} [Fintype ι]

def area (R : ℝ → ℝ) (θ : ι → ℝ → ℝ) (x : ℝ) :=
  ∑ i, R x ^ 2 * wt (θ i x)

def chord (R θ : ℝ → ℝ) (x : ℝ) := 2 * R x * sin (θ x)
def flux (R θ v : ℝ → ℝ) (x : ℝ) := R x * cos (θ x) * v x

theorem chord_deriv {R θ : ℝ → ℝ} {x r q : ℝ}
    (hr : HasDerivAt R r x) (hq : HasDerivAt θ q x) :
    HasDerivAt (chord R θ) (2*r*sin (θ x)+2*R x*(cos (θ x)*q)) x := by
  exact (hr.const_mul 2).mul hq.sin

theorem first_variation {R : ℝ → ℝ} {θ : ι → ℝ → ℝ} {x r : ℝ} {q v : ι → ℝ}
    (hr : HasDerivAt R r x) (hq : ∀ i, HasDerivAt (θ i) (q i) x)
    (hs : ∑ i, q i = 0) (hv : ∀ i, HasDerivAt (chord R (θ i)) (v i) x) :
    HasDerivAt (area R θ) (∑ i, R x*cos (θ i x)*v i) x := by
  have e : (∑ i, R x*cos (θ i x)*v i) =
      ∑ i, (R x*cos (θ i x)*v i - R x^2*q i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum,hs,mul_zero,sub_zero]
  rw [e]
  unfold area wt
  apply HasDerivAt.fun_sum
  intro i _
  have d := (hr.pow 2).mul ((hq i).sin.mul (hq i).cos)
  rw [(hv i).unique (chord_deriv hr (hq i))]
  convert d using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.mul_apply, Pi.pow_apply]
  linear_combination R x ^ 2 * q i * (sin_sq_add_cos_sq (θ i x))

theorem flux_deriv {R θ v : ℝ → ℝ} {p x r q u : ℝ}
    (hr : HasDerivAt R r x) (hq : HasDerivAt θ q x)
    (hv : HasDerivAt (chord R θ) (v x) x)
    (hu : v x = chord R θ x * u)
    (hd : HasDerivAt v (-(p-1)*chord R θ x*u^2) x) :
    HasDerivAt (flux R θ v) (2*R x^2*(-q*u-(p-2)*wt (θ x)*u^2)) x := by
  have e := hv.unique (chord_deriv hr hq)
  rw [hu] at e
  unfold flux wt
  convert (hr.mul hq.cos).mul hd using 1
  rw [hu]
  simp only [Pi.mul_apply]
  unfold chord at *
  linear_combination R x * cos (θ x) * u * e +
    2 * R x ^ 2 * q * u * (sin_sq_add_cos_sq (θ x))

theorem second_variation {R : ℝ → ℝ} {θ v : ι → ℝ → ℝ} {p x r : ℝ} {q u : ι → ℝ}
    (hr : HasDerivAt R r x) (hq : ∀ i, HasDerivAt (θ i) (q i) x)
    (hv : ∀ i, HasDerivAt (chord R (θ i)) (v i x) x)
    (hu : ∀ i, v i x = chord R (θ i) x * u i)
    (hd : ∀ i, HasDerivAt (v i) (-(p-1)*chord R (θ i) x*u i^2) x)
    (path : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ R y ∧
      (∀ i, DifferentiableAt ℝ (θ i) y) ∧ (∑ i, deriv (θ i) y) = 0 ∧
      (∀ i, HasDerivAt (chord R (θ i)) (v i y) y)) :
    HasDerivAt (deriv (area R θ))
      (2*R x^2*(-lin q u-(p-2)*quad (fun i => wt (θ i x)) u)) x := by
  have eq : deriv (area R θ) =ᶠ[𝓝 x] (fun y => ∑ i, flux R (θ i) (v i) y) := by
    filter_upwards [path] with y hy
    exact (first_variation hy.1.hasDerivAt (fun i => (hy.2.1 i).hasDerivAt)
      hy.2.2.1 hy.2.2.2).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ eq
  have e : 2*R x^2*(-lin q u-(p-2)*quad (fun i => wt (θ i x)) u) =
      ∑ i, 2*R x^2*(-q i*u i-(p-2)*wt (θ i x)*u i^2) := by
    unfold lin quad
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact HasDerivAt.fun_sum fun i _ => flux_deriv hr (hq i) (hv i) (hu i) (hd i)

theorem velocity_form {t u q : ι → ℝ} {r : ℝ}
    (hs : ∑ i, q i = 0)
    (he : ∀ i, q i = t i*(u i-r)) : lin q u = variance t u := by
  have f : lin t u = r * ∑ i, t i := by
    apply sub_eq_zero.mp
    rw [← hs]
    unfold lin
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
  have e : lin q u = quad t u - r*lin t u := by
    unfold lin quad
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
  rw [e,variance,f]
  field_simp

end
end Polygon

