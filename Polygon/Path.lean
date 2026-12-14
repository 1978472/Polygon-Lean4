import Polygon.Maximal
import Polygon.Power
namespace Polygon
open Real Filter Topology
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem along_path (hn : 3 ≤ Fintype.card ι) {p x : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4)
    (a : ι → ℝ → ℝ) (h : Admissible (fun i => a i x))
    (ha : ∀ i, ContDiffAt ℝ 2 (a i) x)
    (aff : ∀ i, HasDerivAt (deriv (fun t => (a i t)^p)) 0 x)
    (transverse : ∀ c : ℝ, ∃ i, deriv (a i) x / a i x ≠ c) :
    let F := fun t => Mchain (fun i => a i t) ^ (p/2)
    ContinuousAt F x ∧ deriv (deriv F) x < 0 := by
  haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have one : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  obtain ⟨g,cg,eg⟩ := smooth_realization hn h
  let L : ℝ → Coord ι := fun t => (π,fun i => a i t)
  let R : ℝ → ℝ := fun t => (g (L t)).1
  let θ : ι → ℝ → ℝ := fun i t => (g (L t)).2 i
  let v : ι → ℝ → ℝ := fun i => deriv (a i)
  let u := fun i => v i x/a i x
  let q := fun i => deriv (θ i) x
  let w := fun i => wt (θ i x)
  have cl : ContDiffAt ℝ 2 L x := contDiffAt_const.prodMk (contDiffAt_pi.mpr ha)
  have c : ContDiffAt ℝ 2 (g ∘ L) x := cg.comp x cl
  have reg : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ R t ∧ (∀ i, DifferentiableAt ℝ (θ i) t) ∧
      (∀ i, DifferentiableAt ℝ (a i) t) := by

    filter_upwards [c.eventually (by norm_num), cl.eventually (by norm_num)] with t ct lt
    exact ⟨(ct.differentiableAt one).fst,
      fun i => differentiableAt_pi.mp (ct.differentiableAt one).snd i,
      fun i => differentiableAt_pi.mp (lt.differentiableAt one).snd i⟩
  have arc : ∀ᶠ t in 𝓝 x, 0 < R t ∧ (∀ i, 0 < θ i t) ∧
      (∑ i, θ i t) = π ∧ (∀ i, a i t = chord R (θ i) t) := by
    filter_upwards [cl.continuousAt.eventually eg] with t ht
    exact ⟨ht.1,ht.2.1,congrArg Prod.fst ht.2.2,
      fun i => (congrFun (congrArg Prod.snd ht.2.2) i).symm⟩
  have ax := arc.self_of_nhds
  have path : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ R t ∧
      (∀ i, DifferentiableAt ℝ (θ i) t) ∧ (∑ i, deriv (θ i) t) = 0 ∧
      (∀ i, HasDerivAt (chord R (θ i)) (v i t) t) := by
    filter_upwards [reg, eventually_eventually_nhds.mpr arc] with t ht ar
    refine ⟨ht.1,ht.2.1,?_,?_⟩
    · have e : (fun y => ∑ i, θ i y) =ᶠ[𝓝 t] fun _ => π := ar.mono fun _ hy => hy.2.2.1
      have d : HasDerivAt (fun y => ∑ i, θ i y) (∑ i, deriv (θ i) t) t :=
        HasDerivAt.fun_sum fun i _ => (ht.2.1 i).hasDerivAt
      exact d.unique ((hasDerivAt_const t π).congr_of_eventuallyEq e)
    exact fun i => (ht.2.2 i).hasDerivAt.congr_of_eventuallyEq
      (ar.mono fun _ hy => (hy.2.2.2 i).symm)
  obtain ⟨dr,dt,dq,dv⟩ := path.self_of_nhds
  have hp : 0 < p := by linarith
  have eu (i : ι) : v i x = chord R (θ i) x * u i := by
    rw [← ax.2.2.2 i]
    exact (mul_div_cancel₀ _ (h.1 i).ne').symm
  have ad (i : ι) : HasDerivAt (v i) (-(p-1)*chord R (θ i) x*u i^2) x := by
    have cv : ContDiffAt ℝ 1 (v i) x :=
      ((ha i).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiffAt_const (c := (1:ℝ)))
    have d := (cv.differentiableAt le_rfl).hasDerivAt
    have e : HasDerivAt (a i) (a i x*u i) x := by
      rw [ax.2.2.2 i,← eu]
      exact ((ha i).differentiableAt one).hasDerivAt
    rw [← ax.2.2.2 i, ← powered_acceleration hp (h.1 i) e d (reg.mono fun _ k => k.2.2 i) (aff i)]
    exact d
  have d2 := second_variation dr.hasDerivAt (fun i => (dt i).hasDerivAt) dv eu ad path
  have d1 : HasDerivAt (area R θ) (2*R x^2*lin w u) x := by
    have de := first_variation dr.hasDerivAt (fun i => (dt i).hasDerivAt) dq dv
    convert de using 1
    unfold lin w wt
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eu]
    unfold chord
    ring
  have near : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (area R θ) y :=
    path.mono fun _ hy => (first_variation hy.1.hasDerivAt
      (fun i => (hy.2.1 i).hasDerivAt) hy.2.2.1 hy.2.2.2).differentiableAt
  have av : area R θ x = R x^2 * ∑ i, w i := (Finset.mul_sum _ _ _).symm
  have hw : 0 < ∑ i, w i := total_positive hn ax.2.1 ax.2.2.1
  have ap : 0 < area R θ x := av.symm ▸ mul_pos (sq_pos_of_pos ax.1) hw
  have rel (i : ι) : sin (θ i x)*(u i-deriv R x/R x) = cos (θ i x)*q i := by
    have e := (dv i).unique (chord_deriv dr.hasDerivAt (dt i).hasDerivAt)
    rw [eu] at e
    unfold chord at e
    unfold q
    have hr := ax.1
    field_simp
    linarith
  have neg := signed_curvature lo hi (fun i => θ i x) u q hn ax.2.1 ax.2.2.1 hw dq rel transverse
  have e : (fun t => Mchain (fun i => a i t) ^ (p/2)) =ᶠ[𝓝 x]
      (fun t => area R θ t ^ (p/2)) := by
    filter_upwards [arc] with t ht
    rw [chain_formula hn ht.2.1 ht.2.2.1 (R := R t) ht.2.2.2,Finset.mul_sum]
    rfl
  constructor
  · exact (d1.rpow_const (p := p/2) (Or.inl ap.ne')).continuousAt.congr e.symm
  rw [e.deriv.deriv_eq,powered_curvature ax.1 hw av d1 d2 near]
  exact mul_neg_of_pos_of_neg (by have hr := ax.1; positivity) neg
end
end Polygon

