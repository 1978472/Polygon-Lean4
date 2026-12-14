import Polygon.Main
import Mathlib.Algebra.BigOperators.Fin
namespace Polygon
open Real
noncomputable section

def tri (l b : ℝ) (i : Fin 3) := if i = 0 then b else l

theorem tri_sum (l b : ℝ) : ∑ i, tri l b i = b+l+l := by
  simp [tri,Fin.sum_univ_succ,add_assoc]; ring

theorem tri_ok {l b : ℝ} (hb : 0 < b) (hu : b < 2*l) : Admissible (tri l b) := by
  constructor
  · intro i
    unfold tri
    split <;> linarith
  intro i
  have h := Finset.add_sum_erase Finset.univ (tri l b) (Finset.mem_univ i)
  rw [tri_sum] at h
  have le : 2*tri l b i < b+l+l := by unfold tri;split <;> linarith
  linarith

theorem tri_area {l b : ℝ} (hb : 0 < b) (hu : b < 2*l) :
    M (tri l b) = iso l b := by
  have hl : 0 < l := by linarith
  let t := arccos (b/(2*l))
  let R := l/(2*sin t)
  have a : 0 < b/(2*l) := by positivity
  have d : b/(2*l) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have ht : 0 < t := arccos_pos.mpr d
  have h : t < π/2 := arccos_lt_pi_div_two.mpr a
  have e : cos t = b/(2*l) := cos_arccos (by linarith) d.le
  have eb : b = 2*l*cos t := by rw [e];field_simp
  have s := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have hr : 0 < R := by unfold R; positivity
  let θ := tri t (π-2*t)
  have hp (i : Fin 3) : 0 < θ i := by unfold θ tri;split <;> linarith
  have sum : ∑ i, θ i = π := by unfold θ;rw [tri_sum];ring
  have chordEq (i : Fin 3) : tri l b i = 2*R*sin (θ i) := by
    unfold θ tri R
    split
    · rw [sin_pi_sub,sin_two_mul,eb]
      field_simp
    field_simp
  have best := simple_attains (by simp : 3 ≤ Fintype.card (Fin 3)) hr hp sum chordEq
  have sq : Real.sqrt (4*l^2-b^2) = 2*l*sin t := by
    have hsq : 0 ≤ 4*l^2-b^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (show 0 < 2*l+b by positivity)]
    apply (Real.sqrt_eq_iff_eq_sq hsq (by positivity)).mpr
    rw [eb]
    linear_combination -4*l^2*(sin_sq_add_cos_sq t)
  have w : ∑ i, wt (θ i) = 4*(sin t)^3*cos t := by
    simp [Fin.sum_univ_succ,θ,tri,wt,sin_pi_sub,cos_pi_sub,sin_two_mul,cos_two_mul]
    linear_combination -4*sin t*cos t*(sin_sq_add_cos_sq t)
  rw [M,best.csSup_eq,w,iso,sq,eb]
  unfold R
  field_simp
  ring

theorem counterexamples {p : ℝ} (hp : 4 < p) :
    ∃ a b : Fin 3 → ℝ, Admissible a ∧ Admissible b ∧
      Admissible (fun i => pair p (a i) (b i)) ∧
      M (fun i => pair p (a i) (b i)) ^ (p/2) < M a ^ (p/2)+M b ^ (p/2) := by
  obtain ⟨a,b,A,B,C,ha,ha',hb,hb',hc,hc',ma,mb,mc,gap⟩ := triangle_counterexample hp
  have u : a < 2*(1:ℝ) := by linarith
  have v : b < 2*(1:ℝ) := by linarith
  have eq : (fun i => pair p (tri 1 a i) (tri 1 b i)) = tri (pair p 1 1) (pair p a b) := by
    funext i; unfold tri;split <;> rfl
  refine ⟨tri 1 a,tri 1 b,tri_ok ha u,tri_ok hb v,?_,?_⟩
  · rw [eq];exact tri_ok hc hc'
  rw [eq,tri_area hc hc',tri_area ha u,tri_area hb v,
    (iso_max hc hc').unique mc,(iso_max ha u).unique ma,(iso_max hb v).unique mb]
  exact gap

theorem optimal_range (p : ℝ) (lo : 1 ≤ p) :
    (∀ (n : ℕ), 3 ≤ n → ∀ a b : Fin n → ℝ, Admissible a → Admissible b →
      M a ^ (p/2) + M b ^ (p/2) ≤ M (fun i => pair p (a i) (b i)) ^ (p/2)) ↔ p ≤ 4 := by
  constructor
  · intro universal
    by_contra! gt
    obtain ⟨a,b,ha,hb,_,bad⟩ := counterexamples gt
    exact bad.not_ge (universal 3 le_rfl a b ha hb)
  intro hi n hn a b ha hb
  exact (main_inequality (by simpa using hn) lo hi ha hb).2.2.2.2.1
end
end Polygon


