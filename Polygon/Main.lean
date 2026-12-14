import Polygon.Area
import Polygon.ChainMain
namespace Polygon
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem main_inequality (hn : 3 ≤ Fintype.card ι) {p : ℝ} (lo : 1 ≤ p) (hi : p ≤ 4)
    {a b : ι → ℝ} (ha : Admissible a) (hb : Admissible b) :
    let c := fun i => pair p (a i) (b i)
    Admissible c ∧ IsGreatest (polygonAreas a) (M a) ∧ IsGreatest (polygonAreas b) (M b) ∧
    IsGreatest (polygonAreas c) (M c) ∧
    M a ^ (p/2) + M b ^ (p/2) ≤ M c ^ (p/2) ∧
    (M c ^ (p/2) = M a ^ (p/2) + M b ^ (p/2) ↔ ∃ k : ℝ, 0 < k ∧ ∀ i, b i = k*a i) := by
  have hc := admissible_pair lo ha hb
  refine ⟨hc,(M_eq hn ha).2,(M_eq hn hb).2,(M_eq hn hc).2,?_⟩
  rw [(M_eq hn ha).1,(M_eq hn hb).1,(M_eq hn hc).1]
  by_cases h : propSides a b
  · have e := proportional_eq hn (p := p) (by linarith) ha h
    exact ⟨e.ge,⟨fun _ => h,fun _ => e⟩⟩
  have s := chain_strict hn lo hi ha hb h
  exact ⟨s.le,⟨fun e => (s.ne' e).elim, fun prop => (h prop).elim⟩⟩
end
end Polygon
