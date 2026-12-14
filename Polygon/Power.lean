import Polygon.Variation
import Mathlib.Analysis.Convex.Deriv
namespace Polygon
open Real Set Filter Topology
noncomputable section

theorem power_second {f : ℝ → ℝ} {x a b : ℝ} (p : ℝ)
    (hp : 0 < f x) (hd : HasDerivAt f a x) (hd2 : HasDerivAt (deriv f) b x)
    (hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    HasDerivAt (deriv (fun y => f y ^ p))
      (p * (f x)^(p-1) * (b+(p-1)*a^2/f x)) x := by
  have e : deriv (fun y => f y ^ p) =ᶠ[𝓝 x]
      fun y => deriv f y * p * f y ^ (p-1) := by
    filter_upwards [hn,hd.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
    exact (hy.hasDerivAt.rpow_const (p := p) (Or.inl (ne_of_gt hy'))).deriv
  apply HasDerivAt.congr_of_eventuallyEq _ e
  convert (hd2.mul_const p).mul (hd.rpow_const (p := p-1) (Or.inl hp.ne')) using 1
  rw [hd.deriv,Real.rpow_sub_one hp.ne' (p-1)]
  field_simp


theorem powered_acceleration {f : ℝ → ℝ} {x u b p : ℝ} (hp : 0 < p)
    (hf : 0 < f x) (hd : HasDerivAt f (f x*u) x) (hd2 : HasDerivAt (deriv f) b x)
    (hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (ha : HasDerivAt (deriv (fun y => f y ^ p)) 0 x) :
    b = -(p-1)*f x*u^2 := by
  have e := (power_second p hf hd hd2 hn).unique ha
  have z := (mul_eq_zero.mp e).resolve_left (by positivity)
  field_simp at z
  linarith

theorem powered_curvature {ι : Type*} [Fintype ι] {f : ℝ → ℝ} {x R p : ℝ}
    {w q u : ι → ℝ} (hr : 0 < R) (hw : 0 < ∑ i, w i)
    (hf : f x = R^2 * ∑ i, w i)
    (hd : HasDerivAt f (2*R^2*lin w u) x)
    (hd2 : HasDerivAt (deriv f) (2*R^2*(-lin q u-(p-2)*quad w u)) x)
    (hn : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) :
    deriv (deriv (fun y => f y ^ (p/2))) x =
      p*R^2*f x^(p/2-1)*Q p (lin q u) (variance w u) := by
  have pos : 0 < f x := hf.symm ▸ mul_pos (sq_pos_of_pos hr) hw
  rw [(power_second (p/2) pos hd hd2 hn).deriv,hf]
  unfold Q variance
  field_simp
  ring

theorem strict_midpoint {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (h : ∀ x ∈ Ioo (0:ℝ) 1, deriv (deriv f) x < 0) :
    f 0 + f 1 < 2*f (1/2) := by
  have cv : StrictConcaveOn ℝ (Icc 0 1) f := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc _ _) hc
    rw [interior_Icc]
    exact h
  have m := cv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    zero_ne_one (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at m
  linarith

theorem radial {ι : Type*} [Nonempty ι] {a b : ι → ℝ} {t c : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (h : ∀ i, b i-a i = c*((1-t)*a i+t*b i)) :
    ∃ k : ℝ, 0 < k ∧ ∀ i, b i = k*a i := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have ne : 1-c*t ≠ 0 := by
    intro z
    have e : c*a j = 0 := by
      linear_combination - h j + (b j - a j) * z
    have cz := (mul_eq_zero.mp e).resolve_right (ha j).ne'
    simp [cz] at z
  let k := (1+c*(1-t))/(1-c*t)
  have eq (i : ι) : b i = k*a i := by
    unfold k
    field_simp
    linarith only [h i]
  refine ⟨k,?_,eq⟩
  exact pos_of_mul_pos_left ((hb j).trans_eq (eq j)) (ha j).le
end
end Polygon
