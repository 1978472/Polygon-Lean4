import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Polygon
open Real Set Filter Topology
noncomputable section
def X (p z : ℝ) := z ^ (2/p)
def G (p z : ℝ) := z ^ (1/2 : ℝ) * (4-X p z) ^ (p/4)
def slope (p z : ℝ) := (2-X p z)/(z*(4-X p z))

variable {p z : ℝ}
theorem dx (hz : 0 < z) : HasDerivAt (X p) (2/p * (X p z / z)) z := by
  unfold X
  simpa only [Real.rpow_sub_one hz.ne'] using
    (Real.hasDerivAt_rpow_const (p := 2/p) (Or.inl hz.ne'))

theorem dg (hp : 0 < p) (hz : 0 < z) (hx : X p z < 4) :
    HasDerivAt (G p) (G p z * slope p z) z := by
  have h := sub_pos.mpr hx
  have d := (Real.hasDerivAt_rpow_const (p := 1/2) (Or.inl hz.ne')).mul
    (((dx (p := p) hz).const_sub 4).rpow_const (p := p/4) (Or.inl h.ne'))
  unfold G slope
  convert d using 1
  rw [Real.rpow_sub_one hz.ne', Real.rpow_sub_one h.ne']
  field_simp
  ring

theorem d2g (hp : 0 < p) (hz : 0 < z) (hx : X p z < 4) :
    deriv (deriv (G p)) z = G p z * (2*((p-2)*X p z-2*p))/(p*z^2*(4-X p z)^2) := by
  have h := sub_pos.mpr hx
  have e : deriv (G p) =ᶠ[𝓝 z] fun y => G p y * slope p y := by
    filter_upwards [lt_mem_nhds hz, (dx (p := p) hz).continuousAt.eventually (gt_mem_nhds hx)]
      with y hy hy'
    exact (dg hp hy hy').deriv
  have d := dx (p := p) hz
  have t := (d.const_sub 2).div ((hasDerivAt_id' z).mul (d.const_sub 4)) (mul_pos hz h).ne'
  rw [e.deriv_eq]
  refine ((dg hp hz hx).mul t).deriv.trans ?_
  simp only [Pi.mul_apply, Pi.div_apply]
  unfold slope
  field_simp
  ring

def K (p : ℝ) := (2*p/(p-2)) ^ (p/2)
theorem sharp_section (hp : 4 < p) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < (2:ℝ)^p ∧
    2 * G p ((a+b)/2) < G p a + G p b := by
  have h : 0 < p := by linarith
  have h2 : 0 < p-2 := by linarith
  have hn : 0 < 2*p/(p-2) := by positivity
  have hk : 0 < K p := Real.rpow_pos_of_pos hn _
  have hm : (4:ℝ) ^ (p/2) = (2:ℝ)^p := by
    rw [show (4:ℝ) = (2:ℝ)^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    ring_nf
  have hl : K p < (2:ℝ)^p := by
    rw [← hm]
    exact Real.rpow_lt_rpow hn.le ((div_lt_iff₀ h2).mpr (by linarith)) (by positivity)
  have inv (x : ℝ) (hx : 0 < x) : X p (x^(p/2)) = x := by
    unfold X
    rw [← Real.rpow_mul hx.le, show p/2*(2/p) = 1 by field_simp, Real.rpow_one]
  have mono : StrictMonoOn (X p) (Ioi 0) :=
    fun _ ha _ _ hab => Real.rpow_lt_rpow (le_of_lt ha) hab (by positivity)
  have bounds (x : ℝ) (hx : x ∈ Ioo (K p) ((2:ℝ)^p)) :
      0 < x ∧ 2*p/(p-2) < X p x ∧ X p x < 4 := by
    have xp := hk.trans hx.1
    have lo := mono (show K p ∈ Ioi 0 from hk) xp hx.1
    have hi := mono (show x ∈ Ioi 0 from xp) (xp.trans hx.2) hx.2
    unfold K at lo
    rw [inv _ hn] at lo
    rw [← hm, inv _ (by norm_num)] at hi
    exact ⟨xp,lo,hi⟩
  have cv : StrictConvexOn ℝ (Ioo (K p) ((2:ℝ)^p)) (G p) := by
    apply strictConvexOn_of_deriv2_pos' (convex_Ioo _ _)
    · intro x hx
      obtain ⟨hx',_,hu⟩ := bounds x hx
      exact (dg h hx' hu).continuousAt.continuousWithinAt
    intro x hx
    obtain ⟨hx',hd,hu⟩ := bounds x hx
    change 0 < deriv (deriv (G p)) x
    rw [d2g h hx' hu]
    have hnum : 0 < (p-2)*X p x - 2*p := by linarith [(div_lt_iff₀ h2).mp hd]
    have pos := sub_pos.mpr hu
    unfold G
    positivity
  obtain ⟨a,ha,ha'⟩ := exists_between hl
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  refine ⟨a,b,hk.trans ha,hb,hb',?_⟩
  have mid := cv.2 ⟨ha,ha'⟩ ⟨ha.trans hb,hb'⟩ hb.ne
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (0:ℝ)<1/2) (by norm_num)
  simp only [smul_eq_mul] at mid
  rw [show (a+b)/2 = 1/2*a+1/2*b by ring]
  linarith
end
end Polygon

