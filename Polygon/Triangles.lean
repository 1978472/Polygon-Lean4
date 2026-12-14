import Polygon.Sharp
namespace Polygon
noncomputable section
open Real

/-- The endpoints are (0,0),(b,0) and the apex is (x,y).
    Reflection lets us take y positive. Both legs have length l. -/
def triangleAreas (l b : ℝ) : Set ℝ :=
  {A | ∃ x y : ℝ, 0 < y ∧ x^2+y^2=l^2 ∧ (x-b)^2+y^2=l^2 ∧ A=b*y/2}

def iso (l b : ℝ) := b * Real.sqrt (4*l^2-b^2) / 4

theorem iso_max {l b : ℝ} (hb : 0 < b) (hl : b < 2*l) :
    IsGreatest (triangleAreas l b) (iso l b) := by
  have h : 0 < 4*l^2-b^2 := by nlinarith [mul_pos (sub_pos.mpr hl) (add_pos hb (hb.trans hl))]
  have sq := Real.sq_sqrt h.le
  refine ⟨⟨b/2,Real.sqrt (4*l^2-b^2)/2,by positivity,by linarith,by linarith,?_⟩,?_⟩
  · unfold iso
    ring
  rintro A ⟨x,y,hy,h1,h2,rfl⟩
  have hx : x = b/2 := by
    apply mul_left_cancel₀ hb.ne'
    linarith
  subst x
  have he : 2*y = Real.sqrt (4*l^2-b^2) := by
    exact ((Real.sqrt_eq_iff_eq_sq h.le (by positivity : 0 ≤ 2*y)).mpr (by linarith)).symm
  unfold iso
  rw [← he]
  exact le_of_eq (by ring)

def pair (p a b : ℝ) := (a^p+b^p)^(p⁻¹)

theorem iso_scale {b t : ℝ} (ht : 0 < t) :
    iso t (t*b) = t^2 * iso 1 b := by
  unfold iso
  rw [show 4*t^2-(t*b)^2 = t^2*(4*1^2-b^2) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  ring

theorem iso_section {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (hu : z < (2:ℝ)^p) :
    iso 1 (z^(p⁻¹)) ^ (p/2) = G p z / (4:ℝ)^(p/2) := by
  have hx : (z^(p⁻¹))^2 = X p z := by
    unfold X
    rw [← Real.rpow_mul_natCast hz.le, show p⁻¹*(↑(2:ℕ) : ℝ) = 2/p by push_cast; ring]
  have hh : z^(p⁻¹) < 2 := by
    simpa [Real.rpow_rpow_inv (by norm_num : (0:ℝ) ≤ 2) hp.ne'] using
      Real.rpow_lt_rpow hz.le hu (inv_pos.mpr hp)
  have he : 0 < 4-X p z := by
    rw [← hx]
    nlinarith [Real.rpow_pos_of_pos hz (p⁻¹)]
  unfold iso G
  rw [one_pow,mul_one,hx,Real.div_rpow (by positivity) (by norm_num),
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hz.le,
    show p⁻¹*(p/2) = 1/2 by field_simp, Real.sqrt_eq_rpow, ← Real.rpow_mul he.le,
    show (1:ℝ)/2*(p/2) = p/4 by ring]

theorem triangle_counterexample {p : ℝ} (hp : 4 < p) :
    ∃ (a b A B C : ℝ), 0 < a ∧ a < 2 ∧ 0 < b ∧ b < 2 ∧
      0 < pair p a b ∧ pair p a b < 2 * pair p 1 1 ∧
      IsGreatest (triangleAreas 1 a) A ∧ IsGreatest (triangleAreas 1 b) B ∧
      IsGreatest (triangleAreas (pair p 1 1) (pair p a b)) C ∧
      C^(p/2) < A^(p/2)+B^(p/2) := by
  obtain ⟨x,y,hx,hxy,hy,gap⟩ := sharp_section hp
  have h : 0 < p := by linarith
  have yp := hx.trans hxy
  have xu := hxy.trans hy
  let z := (x+y)/2
  have zp : 0 < z := by unfold z; positivity
  have zu : z < (2:ℝ)^p := by unfold z; linarith
  have bound (v : ℝ) (hv : 0 < v) (hv' : v < (2:ℝ)^p) : v^(p⁻¹) < 2 := by
    simpa [Real.rpow_rpow_inv (by norm_num : (0:ℝ) ≤ 2) h.ne'] using
      Real.rpow_lt_rpow hv.le hv' (inv_pos.mpr h)
  let a := x^(p⁻¹)
  let b := y^(p⁻¹)
  let t := pair p 1 1
  have ha : 0 < a := Real.rpow_pos_of_pos hx _
  have hb : 0 < b := Real.rpow_pos_of_pos yp _
  have ah : a < 2 := bound x hx xu
  have bh : b < 2 := bound y yp hy
  have zh := bound z zp zu
  have et : t = (2:ℝ)^(p⁻¹) := by unfold t pair; rw [Real.one_rpow,one_add_one_eq_two]
  have ht : 0 < t := by rw [et]; positivity
  have ec : pair p a b = t*z^(p⁻¹) := by
    unfold a b pair
    rw [Real.rpow_inv_rpow hx.le h.ne', Real.rpow_inv_rpow yp.le h.ne', et,
      ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) zp.le, show 2*z=x+y by unfold z; ring]
  have hc : 0 < pair p a b := by rw [ec]; positivity
  have ch : pair p a b < 2*t := by rw [ec,mul_comm 2]; exact mul_lt_mul_of_pos_left zh ht
  refine ⟨a,b,iso 1 a,iso 1 b,iso t (pair p a b),ha,ah,hb,bh,hc,ch,
    iso_max ha (by linarith),iso_max hb (by linarith),iso_max hc ch,?_⟩
  have hs : (t^2)^(p/2) = 2 := by
    rw [← Real.rpow_natCast_mul ht.le, show (↑(2:ℕ) : ℝ)*(p/2)=p by push_cast; ring,
      et,Real.rpow_inv_rpow (by norm_num) h.ne']
  rw [ec,iso_scale ht,Real.mul_rpow (sq_nonneg _) (by unfold iso; positivity),
    hs,iso_section h zp zu,iso_section h hx xu,iso_section h yp hy,
    ← add_div,← mul_div_assoc]
  exact div_lt_div_of_pos_right gap (by positivity)
end
end Polygon

