import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Polygon
noncomputable section
open Real
abbrev Vec := ℝ × ℝ
def normSq (x : Vec) := x.1^2 + x.2^2
def det (x y : Vec) := x.1*y.2 - x.2*y.1
def ct (a : ℝ) := cos a / sin a

theorem merger (a b : ℝ) (h : 0 < a+b) (x y : Vec) :
    2*det x y + ((a*b-1)/(a+b))*normSq (x+y) ≤ a*normSq x + b*normSq y := by
  rw [div_mul_eq_mul_div, ← le_sub_iff_add_le', div_le_iff₀ h]
  simp only [normSq, det, Prod.fst_add, Prod.snd_add]
  linarith only [sq_nonneg (a*x.1-x.2-b*y.1-y.2), sq_nonneg (a*x.2+x.1-b*y.2+y.1)]

theorem ct_add (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b < π) :
    0 < ct a + ct b ∧ ct (a+b) = (ct a * ct b - 1)/(ct a + ct b) := by
  have u := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have v := sin_pos_of_pos_of_lt_pi hb (by linarith)
  have w := sin_pos_of_pos_of_lt_pi (show 0 < a+b by linarith) hs
  have eq : ct a + ct b = sin (a+b)/(sin a*sin b) := by
    unfold ct
    rw [sin_add]
    field_simp
    ring
  have pos : 0 < ct a + ct b := eq.symm ▸ div_pos w (mul_pos u v)
  refine ⟨pos, (eq_div_iff pos.ne').mpr ?_⟩
  rw [eq]
  unfold ct
  rw [cos_add]
  field_simp

-- Edges are accumulated in boundary order. The closing edge is implicit.
def fan : Vec → List (ℝ × Vec) → ℝ
  | _, [] => 0
  | x, (_,y)::l => 2*det x y + fan (x+y) l

def cost : List (ℝ × Vec) → ℝ
  | [] => 0
  | (b,y)::l => ct b * normSq y + cost l

def total : List (ℝ × Vec) → ℝ
  | [] => 0
  | (b,_)::l => b + total l

def endpoint : Vec → List (ℝ × Vec) → Vec
  | x, [] => x
  | x, (_,y)::l => endpoint (x+y) l

theorem total_nonneg (l : List (ℝ × Vec)) (hl : ∀ e ∈ l, 0 < e.1) : 0 ≤ total l := by
  induction l with
  | nil => exact le_rfl
  | cons e l ih =>
    exact add_nonneg (hl e (by simp)).le (ih fun f hf => hl f (by simp [hf]))

theorem chain_bound (l : List (ℝ × Vec)) (x : Vec) (a : ℝ)
    (hl : ∀ e ∈ l, 0 < e.1) (ha : 0 < a) (hs : a + total l < π) :
    fan x l + ct (a + total l) * normSq (endpoint x l) ≤ ct a * normSq x + cost l := by
  induction l generalizing x a with
  | nil => simp [total, endpoint, cost, fan]
  | cons e l ih =>
    obtain ⟨b,y⟩ := e
    have hb : 0 < b := hl (b,y) (by simp)
    have ht : ∀ f ∈ l, 0 < f.1 := fun f hf => hl f (by simp [hf])
    simp only [total, ← add_assoc] at hs
    obtain ⟨h,k⟩ := ct_add a b ha hb (by linarith [total_nonneg l ht])
    have m := merger _ _ h x y
    rw [← k] at m
    simp only [fan, total, endpoint, cost, ← add_assoc]
    linarith only [m, ih (x+y) (a+b) ht (by linarith) hs]

theorem closed_bound (l : List (ℝ × Vec)) (x : Vec) (a c : ℝ)
    (hl : ∀ e ∈ l, 0 < e.1) (ha : 0 < a) (hc : 0 < c) (hs : a + total l + c = π) :
    fan x l ≤ ct a * normSq x + cost l + ct c * normSq (-endpoint x l) := by
  have h := chain_bound l x a hl ha (by linarith)
  rw [show a + total l = π - c by linarith, show ct (π-c) = -ct c by
    simp [ct, cos_pi_sub, sin_pi_sub, neg_div]] at h
  rw [show normSq (-endpoint x l) = normSq (endpoint x l) by simp [normSq]]
  linarith
end
end Polygon


