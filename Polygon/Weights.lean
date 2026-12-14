import Polygon.Angles
namespace Polygon
open Real
noncomputable section
def wt (x : ℝ) := sin x * cos x

theorem wt_eq {x : ℝ} (hx : 0 < x) (hu : x < π/2) :
    wt x = tan x/(1+tan x^2) := by
  have c := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_pos],hu⟩
  unfold wt
  rw [eq_div_iff (by positivity : 1+tan x^2 ≠ 0),tan_eq_sin_div_cos]
  field_simp
  nlinarith only [congrArg (fun y : ℝ => sin x * y) (sin_sq_add_cos_sq x)]

theorem weights {x : ℝ} (hx : 0 < x) (hu : x < π/2) :
    0 < wt x ∧ wt x < tan x ∧ tan x*wt x/(tan x+2*wt x) = H (tan x) := by
  have ht := tan_pos_of_pos_of_lt_pi_div_two hx hu
  rw [wt_eq hx hu]
  refine ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_,?_⟩
  · nlinarith only [pow_pos ht 3]
  unfold H
  field_simp
  ring

variable {ι : Type*} [Fintype ι]
theorem angle_sums (θ : ι → ℝ) (hn : 2 ≤ Fintype.card ι) (h : ∀ i, 0 < θ i)
    (hs : (∑ i, θ i) < π/2) :
    (∑ i, tan (θ i)) < tan (∑ i, θ i) ∧ H (tan (∑ i, θ i)) < ∑ i, H (tan (θ i)) := by
  let l := Finset.univ.toList.map θ
  have len : 2 ≤ l.length := by simpa [l] using hn
  have pos : ∀ a ∈ l, 0 < a := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact h i
  have bound : l.sum < π/2 := by simpa [l,Finset.sum_map_toList] using hs
  have aux : (l.map tan).sum < tan l.sum ∧ H (tan l.sum) <
      (l.map (fun x => H (tan x))).sum := by
    generalize l = v at len pos bound ⊢
    cases v with
    | nil => simp at len
    | cons x xs =>
      have ne : xs ≠ [] := by intro e; simp [e] at len
      exact (angle_list x xs (pos _ (by simp)) (fun a ha => pos a (by simp [ha]))
        (by simpa using bound)).2.2 ne
  simpa [l,List.map_map,Function.comp_def,Finset.sum_map_toList] using aux

/-- Index type consists of all minor arcs. The missing major arc has
half-angle π - ∑ θ. Its relative speed has been translated to zero. -/
theorem exterior_angles {p : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4) (θ u : ι → ℝ)
    (hn : 2 ≤ Fintype.card ι) (h : ∀ i, 0 < θ i) (hs : (∑ i, θ i) < π/2)
    (hw : 0 < (∑ i, wt (θ i)) - wt (∑ i, θ i)) (hu : ∃ i, u i ≠ 0) :
    Q p (quad (fun i => tan (θ i)) u + lin (fun i => tan (θ i)) u ^ 2 /
        (tan (∑ i, θ i) - ∑ i, tan (θ i)))
      (quad (fun i => wt (θ i)) u - lin (fun i => wt (θ i)) u ^ 2 /
        ((∑ i, wt (θ i)) - wt (∑ i, θ i))) < 0 := by
  let j := hu.choose
  have le (i : ι) : θ i ≤ ∑ k, θ k :=
    Finset.single_le_sum (f := θ) (fun k _ => (h k).le) (Finset.mem_univ i)
  have sp := (h j).trans_le (le j)
  have w := fun i => weights (h i) ((le i).trans_lt hs)
  have gap := angle_sums θ hn h hs
  rw [wt_eq sp hs] at hw ⊢
  apply exterior lo hi (fun i => (w i).1) (fun i => (w i).2.1) hu
    (tan_pos_of_pos_of_lt_pi_div_two sp hs) (sub_pos.mpr gap.1) hw
  exact gap.2.trans_eq (Finset.sum_congr rfl fun i _ => (w i).2.2.symm)
end
end Polygon

