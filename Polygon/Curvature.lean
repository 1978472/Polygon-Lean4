import Polygon.Smooth
namespace Polygon
open Real
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Away (j : ι) := ↥(Finset.univ.erase j)
theorem split_sum (j : ι) (f : ι → ℝ) : ∑ i, f i = f j + ∑ i : Away j, f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  exact congrArg (f j + ·) (Finset.sum_subtype _ (fun _ => Iff.rfl) f)

theorem shift_lin (j : ι) (w u : ι → ℝ) :
    lin (fun i : Away j => w i) (fun i => u i-u j) = lin w u - u j * ∑ i, w i := by
  unfold lin
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, split_sum j]
  simp only [mul_comm (u j) (w j),sub_self,zero_add]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem shift_var (j : ι) (w u : ι → ℝ) (h : ∑ i, w i ≠ 0) :
    variance w u = quad (fun i : Away j => w i) (fun i => u i-u j) -
      lin (fun i : Away j => w i) (fun i => u i-u j)^2 / (w j+∑ i : Away j, w i) := by
  have e : quad (fun i : Away j => w i) (fun i => u i-u j) = quad w (fun i => u i-u j) := by
    unfold quad
    rw [split_sum j (fun i => w i * (u i-u j)^2)]
    simp
  rw [e,center,shift_lin,← split_sum j w, variance]
  field_simp
  ring

theorem signed_curvature {p r : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4)
    (θ u q : ι → ℝ) (hn : 3 ≤ Fintype.card ι) (hp : ∀ i, 0 < θ i)
    (hs : ∑ i, θ i = π) (hw : 0 < ∑ i, wt (θ i)) (hq : ∑ i, q i = 0)
    (he : ∀ i, sin (θ i)*(u i-r) = cos (θ i)*q i)
    (hu : ∀ c, ∃ i, u i ≠ c) :
    Q p (lin q u) (variance (fun i => wt (θ i)) u) < 0 := by
  have solve (i : ι) (h : cos (θ i) ≠ 0) : q i = tan (θ i)*(u i-r) := by
    rw [tan_eq_sin_div_cos, div_mul_eq_mul_div,eq_div_iff h,mul_comm]
    exact (he i).symm
  have ac (i : ι) (h : θ i < π/2) : cos (θ i) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hp i,pi_pos],h⟩).ne'
  by_cases all : ∀ i, θ i < π/2
  · rw [velocity_form (t := fun i => tan (θ i)) hq (fun i => solve i (ac i (all i)))]
    exact acute lo hi (fun i => (weights (hp i) (all i)).1)
      (fun i => (weights (hp i) (all i)).2.1) hu
  push Not at all
  obtain ⟨j,hj⟩ := all
  let φ : Away j → ℝ := fun i => θ i
  let v : Away j → ℝ := fun i => u i-u j
  have sz : 2 ≤ Fintype.card (Away j) := by
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
    omega
  have sum : θ j + ∑ i, φ i = π := (split_sum j θ).symm.trans hs
  have sm (i : Away j) : φ i < π/2 := by
    have b : (Finset.univ.erase i).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
    have e := Finset.add_sum_erase Finset.univ φ (Finset.mem_univ i)
    have a : 0 < ∑ k ∈ Finset.univ.erase i, φ k := Finset.sum_pos (fun k _ => hp k) b
    linarith
  have nz : ∃ i, v i ≠ 0 := by
    obtain ⟨i,ne⟩ := hu (u j)
    have ij : i ≠ j := fun e => ne (congrArg u e)
    exact ⟨⟨i,Finset.mem_erase.mpr ⟨ij,Finset.mem_univ _⟩⟩,sub_ne_zero.mpr ne⟩
  rw [shift_var j _ _ hw.ne']
  rcases eq_or_lt_of_le hj with d|d
  · have er : u j = r := by
      have ej := he j
      simpa [← d,sub_eq_zero] using ej
    have l : lin q u = quad (fun i => tan (φ i)) v := by
      have e := shift_lin j q u
      rw [hq,mul_zero,sub_zero] at e
      rw [← e]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [solve i (ac i (sm i)), ← er]
      unfold φ v
      ring
    rw [l,show wt (θ j) = 0 by simp [wt,← d],zero_add]
    exact diameter lo hi (t := fun i => tan (φ i)) (w := fun i => wt (φ i))
      (fun i => (weights (hp i) (sm i)).1) (fun i => (weights (hp i) (sm i)).2.1) nz
  have sub : (∑ i, φ i) < π/2 := by linarith
  have a := nz.choose
  have pos : 0 < ∑ i, φ i := (hp a).trans_le
    (Finset.single_le_sum (f := φ) (fun i _ => (hp i).le) (Finset.mem_univ a))
  have hj' : θ j = π - ∑ i, φ i := by linarith
  have co : ∀ i, cos (θ i) ≠ 0 := by
    intro i
    by_cases e : i = j
    · rw [e,hj',cos_pi_sub]
      exact neg_ne_zero.mpr (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],sub⟩).ne'
    exact ac i (sm ⟨i,Finset.mem_erase.mpr ⟨e,Finset.mem_univ _⟩⟩)
  have t := (angle_sums φ sz (fun i => hp i) sub).1
  have tn : (∑ i, tan (θ i)) ≠ 0 := by
    rw [split_sum j,hj',tan_pi_sub]
    change -tan (∑ i, φ i) + (∑ i, tan (φ i)) ≠ 0
    exact ne_of_lt (by linarith)
  have wj : wt (θ j) = -wt (∑ i, φ i) := by rw [hj']; simp [wt,sin_pi_sub,cos_pi_sub]
  rw [split_sum j,wj,neg_add_eq_sub] at hw
  rw [velocity_form (t := fun i => tan (θ i)) hq (fun i => solve i (co i)),
    shift_var j _ _ tn,wj,neg_add_eq_sub,hj',tan_pi_sub,neg_add_eq_sub,
    show (∑ i : Away j, tan (θ i)) - tan (∑ i, φ i) =
      -(tan (∑ i, φ i) - ∑ i, tan (φ i)) by unfold φ; ring,div_neg,sub_neg_eq_add]
  exact exterior_angles lo hi φ v sz (fun i => hp i) sub hw nz
end
end Polygon

