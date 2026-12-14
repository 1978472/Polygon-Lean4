import Polygon.Triangles
import Mathlib.Analysis.MeanInequalities
namespace Polygon
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def Admissible (a : ι → ℝ) := (∀ i, 0 < a i) ∧
  ∀ i, a i < ∑ j ∈ Finset.univ.erase i, a j

theorem pair_add {p a b c d : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    pair p (a+c) (b+d) ≤ pair p a b + pair p c d := by
  let f : Bool → ℝ := fun i => if i then b else a
  let g : Bool → ℝ := fun i => if i then d else c
  have h := Real.Lp_add_le_of_nonneg Finset.univ (f := f) (g := g) hp
    (by intro i _; cases i <;> simp [f,ha,hb])
    (by intro i _; cases i <;> simp [g,hc,hd])
  simpa [Fintype.sum_bool,f,g,pair,one_div,add_comm,add_left_comm,add_assoc] using h

omit [Fintype ι] in
theorem pair_sum {p : ℝ} (hp : 1 ≤ p) {a b : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hb : ∀ i, 0 < b i) (s : Finset ι) :
    pair p (∑ i ∈ s, a i) (∑ i ∈ s, b i) ≤ ∑ i ∈ s, pair p (a i) (b i) := by
  have pp : 0 < p := by linarith
  induction s using Finset.induction_on with
  | empty => simp [pair,Real.zero_rpow pp.ne',Real.zero_rpow (inv_pos.mpr pp).ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    exact (pair_add hp (ha i).le (hb i).le (Finset.sum_nonneg fun j _ => (ha j).le)
      (Finset.sum_nonneg fun j _ => (hb j).le)).trans (by linarith)

theorem admissible_pair {p : ℝ} (hp : 1 ≤ p) {a b : ι → ℝ}
    (ha : Admissible a) (hb : Admissible b) : Admissible (fun i => pair p (a i) (b i)) := by
  have pp : 0 < p := by linarith
  constructor
  · intro i
    have u := ha.1 i
    have v := hb.1 i
    unfold pair
    positivity
  intro i
  apply lt_of_lt_of_le _ (pair_sum hp ha.1 hb.1 (Finset.univ.erase i))
  unfold pair
  have u := ha.1 i
  have v := hb.1 i
  exact Real.rpow_lt_rpow (by positivity)
    (add_lt_add (Real.rpow_lt_rpow u.le (ha.2 i) pp)
      (Real.rpow_lt_rpow v.le (hb.2 i) pp)) (inv_pos.mpr pp)
end
end Polygon

