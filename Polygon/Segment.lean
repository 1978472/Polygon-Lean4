import Polygon.Path
namespace Polygon
open Real Filter Topology Set
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def propSides (a b : ι → ℝ) := ∃ k : ℝ, 0 < k ∧ ∀ i, b i = k*a i
def Z (p a b t : ℝ) := (1-t)*a^p+t*b^p
def segment (p a b t : ℝ) := (Z p a b t)^(p⁻¹)

theorem scale_ok {a : ι → ℝ} (ha : Admissible a) {k : ℝ} (hk : 0 < k) :
    Admissible (fun i => k*a i) := by
  refine ⟨fun i => mul_pos hk (ha.1 i),fun i => ?_⟩
  rw [← Finset.mul_sum]
  exact mul_lt_mul_of_pos_left (ha.2 i) hk

theorem scale_M (hn : 3 ≤ Fintype.card ι) {a : ι → ℝ} (ha : Admissible a)
    {p k : ℝ} (hk : 0 < k) :
    Mchain (fun i => k*a i) ^ (p/2) = k^p*Mchain a ^ (p/2) := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R,θ,hr,ht,hs,e⟩ := arc_existence ha
  have eq (i : ι) : k*a i = 2*(k*R)*sin (θ i) := by rw [e];ring
  have hw := total_positive hn ht hs
  rw [chain_formula hn ht hs eq,chain_formula hn ht hs e,mul_pow,mul_assoc,
    Real.mul_rpow (sq_nonneg _) (by positivity),← Real.rpow_natCast_mul hk.le,
    show (↑(2:ℕ):ℝ)*(p/2) = p by push_cast; ring]

omit [Fintype ι] [DecidableEq ι] in
theorem prop_power {p : ℝ} {a b : ι → ℝ} (hp : 0 < p) (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (h : propSides (fun i => a i ^ p) (fun i => b i ^ p)) :
    propSides a b := by
  obtain ⟨k,hk,e⟩ := h
  refine ⟨k^(p⁻¹),by positivity,fun i => ?_⟩
  have t := congrArg (fun v : ℝ => v^(p⁻¹)) (e i)
  simpa only [Real.mul_rpow hk.le (Real.rpow_nonneg (ha i).le p),
    Real.rpow_rpow_inv (ha i).le hp.ne',Real.rpow_rpow_inv (hb i).le hp.ne'] using t

theorem segment_ok {p t : ℝ} (hp : 1 ≤ p) {a b : ι → ℝ}
    (ha : Admissible a) (hb : Admissible b) (ht : t ∈ Icc (0:ℝ) 1) :
    Admissible (fun i => segment p (a i) (b i) t) := by
  have pp : 0 < p := by linarith
  rcases eq_or_lt_of_le ht.1 with h|h
  · subst t
    simpa [segment,Z,Real.rpow_rpow_inv (ha.1 _).le pp.ne'] using ha
  rcases eq_or_lt_of_le ht.2 with k|k
  · subst t
    simpa [segment,Z,Real.rpow_rpow_inv (hb.1 _).le pp.ne'] using hb
  have z := sub_pos.mpr k
  have f := admissible_pair hp (scale_ok ha (Real.rpow_pos_of_pos z (p⁻¹)))
    (scale_ok hb (Real.rpow_pos_of_pos h (p⁻¹)))
  have eq (i : ι) : segment p (a i) (b i) t =
      pair p ((1-t)^(p⁻¹)*a i) (t^(p⁻¹)*b i) := by
    unfold pair segment Z
    rw [Real.mul_rpow (by positivity) (ha.1 i).le,Real.mul_rpow (by positivity) (hb.1 i).le,
      Real.rpow_inv_rpow z.le pp.ne',Real.rpow_inv_rpow h.le pp.ne']
  simp_rw [eq]
  exact f

theorem segment_curvature (hn : 3 ≤ Fintype.card ι) {p t : ℝ}
    (lo : 1 ≤ p) (hi : p ≤ 4) {a b : ι → ℝ} (ha : Admissible a) (hb : Admissible b)
    (ne : ¬ propSides a b) (ht : t ∈ Icc (0:ℝ) 1) :
    let F := fun y => Mchain (fun i => segment p (a i) (b i) y) ^ (p/2)
    ContinuousAt F t ∧ deriv (deriv F) t < 0 := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have pp : 0 < p := by linarith
  let z := fun i => Z p (a i) (b i)
  let l := fun i => segment p (a i) (b i)
  have h := segment_ok lo ha hb ht
  have zp (i : ι) : 0 < z i t := by
    have A := Real.rpow_pos_of_pos (ha.1 i) p
    have B := Real.rpow_pos_of_pos (hb.1 i) p
    unfold z Z
    rcases eq_or_lt_of_le ht.1 with e|e
    · rw [← e]; simpa
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) A.le) (mul_pos e B)
  have cz (i : ι) : ContDiff ℝ 2 (z i) := by unfold z Z; fun_prop
  have cl (i : ι) : ContDiffAt ℝ 2 (l i) t :=
    (cz i).contDiffAt.rpow_const_of_ne (zp i).ne'
  have e (i : ι) : (fun y => l i y ^ p) =ᶠ[𝓝 t] z i := by
    filter_upwards [(cz i).continuous.continuousAt.eventually (lt_mem_nhds (zp i))] with y hy
    exact Real.rpow_inv_rpow (le_of_lt hy) pp.ne'
  have d (i : ι) : deriv (z i) = fun _ => b i ^ p - a i ^ p := by
    funext y
    have g := (((hasDerivAt_id' y).const_sub 1).mul_const (a i^p)).add
      ((hasDerivAt_id' y).mul_const (b i^p))
    convert g.deriv using 1
    ring
  have aff (i : ι) : HasDerivAt (deriv (fun y => l i y ^ p)) 0 t := by
    apply HasDerivAt.congr_of_eventuallyEq _ (e i).deriv
    rw [d]
    exact hasDerivAt_const _ _
  apply along_path hn lo hi l h cl aff
  intro c
  by_contra! all
  apply ne
  apply prop_power pp ha.1 hb.1
  apply radial (c := c*p) (t := t) (fun i => Real.rpow_pos_of_pos (ha.1 i) _)
    (fun i => Real.rpow_pos_of_pos (hb.1 i) _)
  intro i
  have lp : 0 < l i t := h.1 i
  have D := (((cl i).differentiableAt (by norm_num)).hasDerivAt.rpow_const
    (p := p) (Or.inl lp.ne')).deriv
  rw [(e i).deriv_eq,d,Real.rpow_sub_one lp.ne',show l i t ^ p = z i t from (e i).self_of_nhds] at D
  change b i ^ p - a i ^ p = c*p*z i t
  dsimp only at D
  rw [D, (div_eq_iff lp.ne').mp (all i)]
  field_simp
end
end Polygon

