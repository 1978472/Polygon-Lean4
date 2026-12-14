import Polygon.Exterior
namespace Polygon
open Real
noncomputable section

theorem tangent_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hs : x+y < π/2) :
    tan x + tan y < tan (x+y) ∧ H (tan (x+y)) < H (tan x) + H (tan y) := by
  have cx := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_pos],by linarith⟩
  have cy := cos_pos_of_mem_Ioo (x := y) ⟨by linarith [pi_pos],by linarith⟩
  have cz := cos_pos_of_mem_Ioo (x := x+y) ⟨by linarith [pi_pos],hs⟩
  have a := tan_pos_of_pos_of_lt_pi_div_two hx (by linarith)
  have b := tan_pos_of_pos_of_lt_pi_div_two hy (by linarith)
  have denom : 1-tan x*tan y = cos (x+y)/(cos x*cos y) := by
    rw [tan_eq_sin_div_cos,tan_eq_sin_div_cos,cos_add]
    field_simp

  have h : 0 < 1-tan x*tan y := by rw [denom]; exact div_pos cz (mul_pos cx cy)
  have add : tan (x+y) = (tan x+tan y)/(1-tan x*tan y) := by
    rw [denom,tan_eq_sin_div_cos,tan_eq_sin_div_cos,tan_eq_sin_div_cos,sin_add]
    field_simp

  rw [add]
  refine ⟨(lt_div_iff₀ h).mpr ?_, tangent_gap _ _ a b (sub_pos.mp h)⟩
  nlinarith only [mul_pos (add_pos a b) (mul_pos a b)]

theorem angle_list (x : ℝ) (l : List ℝ) (hx : 0 < x)
    (hl : ∀ y ∈ l, 0 < y) (hs : x + l.sum < π/2) :
    tan x + (l.map tan).sum ≤ tan (x+l.sum) ∧
    H (tan (x+l.sum)) ≤ H (tan x) + (l.map (fun t => H (tan t))).sum ∧
    (l ≠ [] → tan x + (l.map tan).sum < tan (x+l.sum) ∧
    H (tan (x+l.sum)) < H (tan x) + (l.map (fun t => H (tan t))).sum) := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    have hy : 0 < y := hl y (by simp)
    have tail : ∀ z ∈ l, 0 < z := fun z hz => hl z (by simp [hz])
    have hsum : 0 ≤ l.sum := List.sum_nonneg (fun i hi => (tail i hi).le)
    simp only [List.sum_cons, ← add_assoc] at hs
    obtain ⟨a,b⟩ := tangent_pair hx hy (by linarith)
    obtain ⟨c,d,_⟩ := ih (x+y) (by linarith) tail hs
    simp only [List.map_cons, List.sum_cons, ← add_assoc]
    have f := lt_of_lt_of_le (add_lt_add_right a _ : tan x + tan y + (l.map tan).sum < _) c
    have g := lt_of_le_of_lt d (add_lt_add_right b _)
    exact ⟨f.le,g.le,fun _ => ⟨f,g⟩⟩
end
end Polygon

