import Polygon.Segment
namespace Polygon
open Real Set
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem proportional_eq (hn : 3 ≤ Fintype.card ι) {p : ℝ} (hp : 0 < p)
    {a b : ι → ℝ} (ha : Admissible a) (prop : propSides a b) :
    Mchain (fun i => pair p (a i) (b i)) ^ (p/2) =
      Mchain a ^ (p/2) + Mchain b ^ (p/2) := by
  obtain ⟨k,hk,h⟩ := prop
  let d := (1+k^p)^(p⁻¹)
  have hd : 0 < d := by unfold d; positivity
  have eq : (fun i => pair p (a i) (b i)) = fun i => d*a i := by
    funext i
    unfold pair d
    rw [h i,Real.mul_rpow hk.le (ha.1 i).le,
      show a i^p+k^p*a i^p = (1+k^p)*a i^p by ring,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg (ha.1 i).le _),
      Real.rpow_rpow_inv (ha.1 i).le hp.ne']
  rw [eq,scale_M hn ha hd,funext h,scale_M hn ha hk,
    show d^p = 1+k^p from Real.rpow_inv_rpow (by positivity) hp.ne']
  ring

theorem chain_strict (hn : 3 ≤ Fintype.card ι) {p : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4)
    {a b : ι → ℝ} (ha : Admissible a) (hb : Admissible b) (ne : ¬ propSides a b) :
    Mchain a ^ (p/2) + Mchain b ^ (p/2) <
      Mchain (fun i => pair p (a i) (b i)) ^ (p/2) := by
  have hp : 0 < p := by linarith
  let F := fun t => Mchain (fun i => segment p (a i) (b i) t) ^ (p/2)
  have mid : F 0 + F 1 < 2*F (1/2) := strict_midpoint
    (fun _ ht => (segment_curvature hn lo hi ha hb ne ht).1.continuousWithinAt)
    (fun _ ht => (segment_curvature hn lo hi ha hb ne (Ioo_subset_Icc_self ht)).2)
  have a0 : (fun i => segment p (a i) (b i) 0) = a := by
    funext i; simp [segment,Z,Real.rpow_rpow_inv (ha.1 i).le hp.ne']
  have a1 : (fun i => segment p (a i) (b i) 1) = b := by
    funext i; simp [segment,Z,Real.rpow_rpow_inv (hb.1 i).le hp.ne']
  let t := (2:ℝ)^(p⁻¹)
  have ht : 0 < t := by unfold t; positivity
  have eq : (fun i => pair p (a i) (b i)) =
      fun i => t*segment p (a i) (b i) (1/2) := by
    funext i
    have pa := Real.rpow_pos_of_pos (ha.1 i) p
    have pb := Real.rpow_pos_of_pos (hb.1 i) p
    unfold pair t segment Z
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by norm_num; positivity)]
    congr 1
    ring
  unfold F at mid
  rw [a0,a1] at mid
  have hh := segment_ok lo ha hb (show (1/2:ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  rw [eq,scale_M hn hh ht,show t^p = 2 from Real.rpow_inv_rpow (by norm_num) hp.ne']
  exact mid
end
end Polygon
