import Polygon.Domain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

namespace Polygon
open Real Filter Set Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem arc_existence {a : ι → ℝ} (h : Admissible a) :
    ∃ (R : ℝ) (θ : ι → ℝ), 0 < R ∧ (∀ i, 0 < θ i) ∧ (∑ i, θ i) = π ∧
      ∀ i, a i = 2*R*sin (θ i) := by
  obtain ⟨j,hj,hm⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  let s := Finset.univ.erase j
  let B := (a j)⁻¹
  let α := fun (t : ℝ) (i : ι) => arcsin (t*a i)
  let f := fun t => ∑ i ∈ s, α t i
  have aj := h.1 j
  have bp : 0 < B := inv_pos.mpr aj
  have ca (i : ι) : Continuous (fun t => α t i) :=
    Real.continuous_arcsin.comp (continuous_id.mul continuous_const)
  have cf : Continuous f := continuous_finset_sum _ fun i _ => ca i
  have ea : α B j = π/2 := by unfold α B; rw [inv_mul_cancel₀ aj.ne',arcsin_one]
  have z : f 0 = 0 := by simp [f,α]
  have pos {t : ℝ} (ht : 0 < t) (i : ι) : 0 < α t i :=
    arcsin_pos.mpr (mul_pos ht (h.1 i))
  have eq {t : ℝ} (ht : 0 < t) (hu : t ≤ B) (i : ι) :
      a i = 2*(1/(2*t))*sin (α t i) := by
    have hle : t*a i ≤ 1 := calc
      _ ≤ t*a j := mul_le_mul_of_nonneg_left (hm i (Finset.mem_univ i)) ht.le
      _ ≤ B*a j := mul_le_mul_of_nonneg_right hu aj.le
      _ = 1 := inv_mul_cancel₀ aj.ne'
    unfold α
    rw [sin_arcsin (by linarith [mul_pos ht (h.1 i)]) hle]
    field_simp
  by_cases full : π/2 ≤ f B
  · obtain ⟨t,ht,e⟩ := intermediate_value_Icc bp.le ((ca j).add cf).continuousOn
      (show π ∈ Icc (α 0 j+f 0) (α B j+f B) from
        ⟨by simp [α,z,pi_pos.le], by linarith⟩)
    change α t j + f t = π at e
    have tp : 0 < t := lt_of_le_of_ne ht.1 (by
      intro he
      rw [← he,z] at e
      simp [α] at e; exact pi_pos.ne e)
    refine ⟨1/(2*t),α t,by positivity,pos tp,?_,eq tp ht.2⟩
    rw [← Finset.add_sum_erase _ _ hj]
    exact e
  have d (i : ι) : HasDerivAt (fun t => α t i) (a i) 0 := by
    have da := (hasDerivAt_id' (0:ℝ)).mul_const (a i)
    have db := (Real.hasDerivAt_arcsin (x := 0*a i) (by norm_num) (by norm_num)).comp 0 da
    simpa [α,Function.comp_def] using db
  have df : HasDerivAt f (∑ i ∈ s, a i) 0 := HasDerivAt.fun_sum fun i _ => d i
  have dt := (df.sub (d j)).tendsto_slope_zero_right
  have dl : 0 < (∑ i ∈ s, a i) - a j := sub_pos.mpr (h.2 j)
  obtain ⟨t,pt,ub,lt⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, t < B from mem_nhdsWithin_of_mem_nhds (gt_mem_nhds bp)).and
    (dt.eventually (lt_mem_nhds dl)))).exists
  change 0 < t at pt
  change t < B at ub
  simp only [Pi.sub_apply,zero_add,smul_eq_mul,z,show α 0 j = 0 by simp [α],
    sub_zero] at lt
  have gt : 0 < f t - α t j := pos_of_mul_pos_right lt (inv_pos.mpr pt).le
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' ub.le (cf.sub (ca j)).continuousOn
    (show (0:ℝ) ∈ Icc (f B - α B j) (f t - α t j) from
      ⟨by linarith,gt.le⟩)
  change f r - α r j = 0 at er
  have rp := pt.trans_le hr.1
  let θ := fun i => if i = j then π - α r j else α r i
  refine ⟨1/(2*r),θ,by positivity,?_,?_,?_⟩
  · intro i
    unfold θ
    split
    · unfold α
      linarith [arcsin_le_pi_div_two (r*a j),pi_pos]
    exact pos rp i
  · rw [← Finset.add_sum_erase _ _ hj]
    have e : ∑ i ∈ s, θ i = f r := Finset.sum_congr rfl fun i hi =>
      if_neg (Finset.mem_erase.mp hi).1
    change θ j + ∑ i ∈ s, θ i = π
    rw [e,show θ j = π - α r j by simp [θ]]
    linarith
  · intro i
    by_cases hij : i = j
    · subst i
      simpa [θ,sin_pi_sub] using eq rp hr.2 j
    simpa [θ,hij] using eq rp hr.2 i
end
end Polygon


