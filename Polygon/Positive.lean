import Polygon.Curvature
import Polygon.Cyclic
namespace Polygon
open Real
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem wt_add {x y : ℝ} (a : 0 < x) (b : 0 < y) (c : x+y < π) :
    wt (x+y) < wt x + wt y := by
  have pos := mul_pos (mul_pos (sin_pos_of_pos_of_lt_pi a (by linarith))
    (sin_pos_of_pos_of_lt_pi b (by linarith))) (sin_pos_of_pos_of_lt_pi (add_pos a b) c)
  have e : wt x+wt y-wt (x+y) = 2*sin x*sin y*sin (x+y) := by
    unfold wt
    rw [sin_add,cos_add]
    linear_combination -sin x*cos x*(sin_sq_add_cos_sq y) - sin y*cos y*(sin_sq_add_cos_sq x)
  linarith

theorem wt_chain (x : ℝ) (l : List ℝ) (ha : 0 < x) (hl : ∀ y ∈ l, 0 < y)
    (hs : x+l.sum < π) : wt (x+l.sum) ≤ wt x + (l.map wt).sum ∧
    (l ≠ [] → wt (x+l.sum) < wt x + (l.map wt).sum) := by
  induction l generalizing x with
  | nil => simp
  | cons y l ih =>
    have b : 0 < y := hl y (by simp)
    have h : ∀ z ∈ l, 0 < z := fun z hz => hl z (by simp [hz])
    have u : 0 ≤ l.sum := List.sum_nonneg fun z hz => (h z hz).le
    simp only [List.sum_cons, ← add_assoc] at hs
    have z := (ih (x+y) (add_pos ha b) h hs).1
    have k := wt_add ha b (by linarith)
    simp only [List.sum_cons,List.map_cons,← add_assoc]
    exact ⟨by linarith,fun _ => by linarith⟩

theorem total_positive {θ : ι → ℝ} (hn : 3 ≤ Fintype.card ι)
    (hp : ∀ i, 0 < θ i) (hs : ∑ i, θ i = π) : 0 < ∑ i, wt (θ i) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨j⟩ := ‹Nonempty ι›
  let l := (Finset.univ.erase j).toList.map θ
  have len : 2 ≤ l.length := by
    simp only [l,List.length_map,Finset.length_toList,Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ]
    omega
  have hl : ∀ y ∈ l, 0 < y := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact hp i
  have sum : l.sum = π - θ j := by
    simp only [l,Finset.sum_map_toList]
    linarith [Finset.add_sum_erase Finset.univ θ (Finset.mem_univ j)]
  have strict : wt l.sum < (l.map wt).sum := by
    have bound : l.sum < π := by linarith [hp j]
    generalize l = v at len hl bound ⊢
    cases v with
    | nil => simp at len
    | cons x xs =>
      have ne : xs ≠ [] := by intro e; simp [e] at len
      exact (wt_chain x xs (hl _ (by simp)) (fun a ha => hl a (by simp [ha]))
        (by simpa using bound)).2 ne
  rw [sum,show wt (π-θ j) = -wt (θ j) by simp [wt,sin_pi_sub,cos_pi_sub]] at strict
  simp only [l,List.map_map,Function.comp_def,Finset.sum_map_toList] at strict
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  linarith
end
end Polygon
