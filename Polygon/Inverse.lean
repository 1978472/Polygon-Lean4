import Polygon.Variation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FiniteDimensional
namespace Polygon
open Real Filter Topology
noncomputable section
variable {ι : Type*} [Fintype ι]

abbrev Coord (ι : Type*) := ℝ × (ι → ℝ)
def chart (x : Coord ι) : Coord ι :=
  (∑ i, x.2 i, fun i => 2*x.1*sin (x.2 i))
def jac (x v : Coord ι) : Coord ι :=
  (∑ i, v.2 i, fun i => 2*v.1*sin (x.2 i)+2*x.1*(cos (x.2 i)*v.2 i))

theorem chart_smooth : ContDiff ℝ 2 (chart (ι := ι)) := by
  unfold chart
  fun_prop

theorem jac_eq (x v : Coord ι) : fderiv ℝ chart x v = jac x v := by
  let L := fun (t : ℝ) => (x.1+t*v.1, fun i => x.2 i+t*v.2 i)
  have dl (a b : ℝ) : HasDerivAt (fun t => a+t*b) b 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
  have e : L 0 = x := by simp [L]
  have d : HasDerivAt L v 0 := (dl _ _).prodMk (hasDerivAt_pi.mpr fun i => dl _ _)
  have hf : HasFDerivAt chart (fderiv ℝ chart x) x :=
    (chart_smooth.differentiable (by norm_num) x).hasFDerivAt
  apply (hf.comp_hasDerivAt_of_eq 0 d e.symm).unique
  apply HasDerivAt.prodMk
  · exact HasDerivAt.fun_sum fun i _ => dl (x.2 i) (v.2 i)
  apply hasDerivAt_pi.mpr
  intro i
  simpa [chart,jac,L,Function.comp_def] using
    (((dl x.1 v.1).const_mul 2).mul (dl (x.2 i) (v.2 i)).sin)

theorem inverse_chart (x : Coord ι) (h : ∀ v, jac x v = 0 → v = 0) :
    ∃ g : Coord ι → Coord ι, g (chart x) = x ∧ ContDiffAt ℝ 2 g (chart x) ∧
      ∀ᶠ y in 𝓝 (chart x), chart (g y) = y := by
  let A := fderiv ℝ chart x
  have inj : Function.Injective A.toLinearMap := by
    intro a b eq
    apply sub_eq_zero.mp
    apply h
    rw [← jac_eq, map_sub]
    exact sub_eq_zero.mpr eq
  let E := (LinearEquiv.ofBijective A.toLinearMap
    ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  have hf : ContDiffAt ℝ 2 chart x := chart_smooth.contDiffAt
  have hn : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have he : HasFDerivAt chart (E : Coord ι →L[ℝ] Coord ι) x :=
    (hf.differentiableAt hn).hasFDerivAt
  exact ⟨hf.localInverse he hn,hf.localInverse_apply_image he hn,
    hf.to_localInverse he hn,(hf.hasStrictFDerivAt' he hn).eventually_right_inverse⟩

theorem kernel_regular {x : Coord ι} (hr : 0 < x.1)
    (hc : ∀ i, cos (x.2 i) ≠ 0) (ht : ∑ i, tan (x.2 i) ≠ 0)
    (v : Coord ι) (hv : jac x v = 0) : v = 0 := by
  have s : ∑ i, v.2 i = 0 := congrArg Prod.fst hv
  have e (i : ι) : x.1*v.2 i = -v.1*tan (x.2 i) := by
    have he : 2*v.1*sin (x.2 i)+2*x.1*(cos (x.2 i)*v.2 i) = 0 :=
      congrFun (congrArg Prod.snd hv) i
    rw [tan_eq_sin_div_cos, ← mul_div_assoc,eq_div_iff (hc i)]
    linarith
  have z := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => e i
  rw [← Finset.mul_sum, ← Finset.mul_sum,s,mul_zero] at z
  have r := neg_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right ht)
  refine Prod.ext r (funext fun i => ?_)
  exact (mul_eq_zero.mp (show x.1*v.2 i = 0 by rw [e,r,neg_zero,zero_mul])).resolve_left hr.ne'

theorem kernel_diameter {x : Coord ι} (hr : 0 < x.1) (j : ι)
    (hd : x.2 j = π/2) (hc : ∀ i, i ≠ j → cos (x.2 i) ≠ 0)
    (v : Coord ι) (hv : jac x v = 0) : v = 0 := by
  have s : ∑ i, v.2 i = 0 := congrArg Prod.fst hv
  have he (i : ι) : 2*v.1*sin (x.2 i)+2*x.1*(cos (x.2 i)*v.2 i) = 0 :=
    congrFun (congrArg Prod.snd hv) i
  have r : v.1 = 0 := by simpa [hd] using he j
  have other (i : ι) (hi : i ≠ j) : v.2 i = 0 := by
    have e := he i
    simp [r,hr.ne',hc i hi] at e
    exact e
  have z : v.2 j = 0 := by
    rw [Finset.sum_eq_single j (fun i _ hij => other i hij) (by simp)] at s
    exact s
  refine Prod.ext r (funext fun i => ?_)
  by_cases hi : i = j
  · subst i; exact z
  exact other i hi
end
end Polygon

